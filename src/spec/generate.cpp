// formallogic -- code generation from the requirements (see generate.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/generate.hpp"
#include "onto/schema.hpp"
#include "mdf/data.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <set>
#include <sstream>

#include "spec/polyhedra.hpp"

namespace spec::gen {

namespace {

using poly::Linear;
using poly::Polyhedron;
using Q = poly::Q;

// ---------------------------------------------------------------- the abstract syntax, built

Target name_(const std::string& n) { return Target{n, std::nullopt, {n}}; }
/// A qualified name ("World.shots") as the target it names.
Target qualified(const std::string& q) {
    Target t;
    std::size_t at = 0;
    while (true) {
        const auto dot = q.find('.', at);
        t.path.push_back(q.substr(at, dot == std::string::npos ? std::string::npos : dot - at));
        if (dot == std::string::npos) break;
        at = dot + 1;
    }
    t.name = t.path[0];
    if (t.path.size() > 1) t.field = t.path[1];
    return t;
}
/// The variable a polyhedron uses for old(x) ("\"@old:x\""), or nothing.
std::optional<std::string> old_of(const std::string& v) {
    const std::string p = "\"@old:";
    if (v.size() > p.size() + 1 && v.rfind(p, 0) == 0 && v.back() == '"') return v.substr(p.size(), v.size() - p.size() - 1);
    if (v.rfind("@old:", 0) == 0) return v.substr(5);
    return std::nullopt;
}
Expr number(const Q& q) {
    Expr e;
    e.kind = Expr::Kind::number;
    e.value = q;
    return e;
}
Expr var(const std::string& n) {
    Expr e;
    e.kind = Expr::Kind::target;
    e.target = n.find('.') != std::string::npos && n[0] != '"' && n[0] != '@' ? qualified(n) : name_(n);  // (p.F: a field)
    return e;
}
Expr bin(char op, Expr a, Expr b) {
    Expr e;
    e.kind = Expr::Kind::binary;
    e.op = op;
    e.kids = {std::move(a), std::move(b)};
    return e;
}
Expr apply(const std::string& f, std::vector<Expr> args) {
    Expr e;
    e.kind = Expr::Kind::apply;
    e.target = name_(f);
    e.kids = std::move(args);
    return e;
}
Cond compare(Expr a, const std::string& op, Expr b) { return Cond{Cond::Kind::compare, op, {std::move(a), std::move(b)}, {}, {}}; }
Cond conj(std::vector<Cond> cs) {
    if (cs.size() == 1) return cs[0];
    return Cond{Cond::Kind::conjunction, "", {}, {}, std::move(cs)};
}
Statement assign(const std::string& x, Expr e) {
    Statement s;
    s.kind = Statement::Kind::assign;
    s.target = x.find('.') != std::string::npos && x[0] != '"' && x[0] != '@' ? qualified(x) : name_(x);  // (r.F: a field)
    s.value = std::move(e);
    return s;
}
Statement call(std::optional<std::string> x, const std::string& service, const std::string& function, std::vector<Expr> args) {
    Statement s;
    s.kind = Statement::Kind::invoke;
    if (x) s.target = name_(*x);
    Invocation v;
    v.service = service;
    v.function = function;
    v.args = std::move(args);
    s.invocation = v;
    return s;
}
Statement ite(Cond c, std::vector<Statement> then, std::vector<Statement> otherwise = {}) {
    Statement s;
    s.kind = Statement::Kind::ite;
    s.cond = std::move(c);
    s.body = std::move(then);
    s.otherwise = std::move(otherwise);
    return s;
}
Statement atomic(std::vector<Statement> body) {
    Statement s;
    s.kind = Statement::Kind::atomic;
    s.body = std::move(body);
    return s;
}
Statement ret(Expr e) {
    Statement s;
    s.kind = Statement::Kind::ret;
    s.value = std::move(e);
    return s;
}

std::string sanitize(const std::string& x) {
    std::string out;
    for (char c : x) out += (std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_';
    return out;
}

/// A linear form as an expression, the variables renamed; nullopt if one is not visible.
std::optional<Expr> expression(const Linear& l, const std::map<std::string, std::string>& rename) {
    std::optional<Expr> out;
    auto add = [&](Expr t, bool negative) {
        if (!out) out = negative ? bin('-', number(Q()), std::move(t)) : std::move(t);
        else out = bin(negative ? '-' : '+', std::move(*out), std::move(t));
    };
    for (const auto& [x, a] : l.coef) {
        auto it = rename.find(x);
        if (it == rename.end()) return std::nullopt;
        const bool neg = a.sign() < 0;
        const Q m = neg ? -a : a;
        Expr t = var(it->second);
        if (!(m == Q(mdf::BigInt(1)))) t = bin('*', number(m), std::move(t));
        add(std::move(t), neg);
    }
    if (l.constant.sign() != 0 || !out) {
        const bool neg = l.constant.sign() < 0;
        if (!out) out = number(l.constant);
        else add(number(neg ? -l.constant : l.constant), neg);
    }
    return out;
}

/// A polyhedron as a condition (its constraints, renamed); nullopt if a variable is not visible.
std::optional<Cond> condition(const Polyhedron& p, const std::map<std::string, std::string>& rename) {
    // the constraints on the same linear form (up to sign) together: e == k, e in [lo, hi], e <= hi, e >= lo
    struct Side {
        std::optional<Q> value;
        bool strict = false;
    };
    std::vector<std::pair<Linear, std::pair<Side, Side>>> forms;  // form ↦ (lower, upper), in order of appearance
    for (const auto& c : p.constraints()) {
        // Σ aᵢxᵢ + k ≤ 0: Σ aᵢxᵢ ≤ -k, or -Σ aᵢxᵢ ≥ k with the first coefficient made positive
        Linear lhs = c.e;
        lhs.constant = Q();
        Q bound = -c.e.constant;
        bool upper = true;
        if (!lhs.coef.empty() && lhs.coef.begin()->second.sign() < 0) {
            for (auto& [x, a] : lhs.coef) a = -a;
            bound = -bound;
            upper = false;
        }
        auto it = std::find_if(forms.begin(), forms.end(), [&](const auto& f) { return f.first.coef == lhs.coef; });
        if (it == forms.end()) {
            forms.push_back({lhs, {}});
            it = forms.end() - 1;
        }
        Side& side = upper ? it->second.second : it->second.first;
        const bool tighter = !side.value || (upper ? bound < *side.value : *side.value < bound) || (bound == *side.value && c.strict);
        if (tighter) side = Side{bound, c.strict};
    }
    std::vector<Cond> cs;
    for (const auto& [lhs, sides] : forms) {
        auto e = expression(lhs, rename);
        if (!e) return std::nullopt;
        const auto& [lo, hi] = sides;
        if (lo.value && hi.value) {
            if (*lo.value == *hi.value && !lo.strict && !hi.strict) {
                cs.push_back(compare(std::move(*e), "==", number(*lo.value)));
            } else {
                Cond m{Cond::Kind::member, "", {std::move(*e)}, {}, {}};
                m.range = Interval(lo.strict ? mdf::absint::Bound::open_at(*lo.value) : mdf::absint::Bound::closed(*lo.value),
                                   hi.strict ? mdf::absint::Bound::open_at(*hi.value) : mdf::absint::Bound::closed(*hi.value));
                cs.push_back(m);
            }
        } else if (hi.value) {
            cs.push_back(compare(std::move(*e), hi.strict ? "<" : "<=", number(*hi.value)));
        } else {
            cs.push_back(compare(std::move(*e), lo.strict ? ">" : ">=", number(*lo.value)));
        }
    }
    if (cs.empty()) return Cond{Cond::Kind::tt, "", {}, {}, {}};
    return conj(std::move(cs));
}

/// The equalities of a polyhedron: e ≤ 0 together with -e ≤ 0.
std::vector<Linear> equalities(const Polyhedron& p) {
    std::vector<Linear> out;
    const auto& cs = p.constraints();
    for (std::size_t i = 0; i < cs.size(); ++i)
        for (std::size_t j = i + 1; j < cs.size(); ++j) {
            if (cs[i].strict || cs[j].strict || cs[i].e.coef.size() != cs[j].e.coef.size()) continue;
            bool opposite = !(cs[i].e.constant + cs[j].e.constant).sign();
            for (const auto& [x, a] : cs[i].e.coef) {
                auto it = cs[j].e.coef.find(x);
                opposite = opposite && it != cs[j].e.coef.end() && (a + it->second).sign() == 0;
            }
            if (opposite) out.push_back(cs[i].e);
        }
    return out;
}

/// x from an equality e = 0 that mentions it: x = -(e - a·x) / a.
Linear solve(const Linear& e, const std::string& x) {
    const Q a = e.coef.at(x);
    Linear rest = e;
    rest.coef.erase(x);
    Linear out;
    for (const auto& [y, b] : rest.coef) out.coef[y] = -b / a;
    out.constant = -rest.constant / a;
    return out;
}

std::set<std::string> vars_of(const Linear& l) {
    std::set<std::string> v;
    for (const auto& [x, a] : l.coef) v.insert(x);
    return v;
}

/// Replace old(x) by the variable "@old:x".
Expr de_old(const Expr& e) {
    if (e.kind == Expr::Kind::apply && e.target.name == "old" && e.kids.size() == 1 && e.kids[0].kind == Expr::Kind::target) {
        Expr v;
        v.kind = Expr::Kind::target;
        v.target = name_("@old:" + e.kids[0].target.to_string());
        return v;
    }
    Expr out = e;
    for (auto& k : out.kids) k = de_old(k);
    return out;
}
Cond de_old(const Cond& c) {
    Cond out = c;
    for (auto& s : out.sides) s = de_old(s);
    for (auto& k : out.kids) k = de_old(k);
    return out;
}

std::string endpoint_service(const std::string& e) { return e.substr(0, e.find('.')); }
std::string endpoint_function(const std::string& e) {
    const auto at = e.find('.');
    return at == std::string::npos ? "" : e.substr(at + 1);
}

// ---------------------------------------------------------------- the requirements, read

struct Attached {
    bool on_return = false;               ///< on the call, or on the return
    std::string function;                 ///< "S.f"
    std::optional<std::string> caller;    ///< for one caller only (a link's, an inclusion's)
    Cond cond;
    Hml requirement;
};
struct Edge {
    std::string from, to;  ///< "A.f" calls "B.g"
    Hml requirement;
};

const std::set<std::string> inclusion_templates = {"Response", "ChainResponse", "AltResponse", "Succession", "ChainSuccession"};
const std::set<std::string> order_templates = {"Precedence", "Succession", "ChainSuccession", "ChainResponse", "Response",
                                               "AltResponse", "AltPrecedence", "ChainPrecedence"};

struct Reading {
    std::vector<Attached> attached;
    std::vector<Edge> links, inclusions, orders;
    std::vector<std::string> mentioned;  ///< the functions called, in order of first mention

    void mention(const std::string& f) {
        if (f.find('.') != std::string::npos && std::find(mentioned.begin(), mentioned.end(), f) == mentioned.end())
            mentioned.push_back(f);
    }
    static std::optional<std::string> callee(const ActionSpec& a) {
        if ((a.kind == ActionSpec::Kind::call || a.kind == ActionSpec::Kind::ret) && a.text.find('.') != std::string::npos) return a.text;
        if (a.kind == ActionSpec::Kind::link && a.to.find('.') != std::string::npos) return a.to;
        return std::nullopt;
    }
    void attach(const ActionSpec& a, const Cond& c, const Hml& root, std::optional<std::string> caller = std::nullopt) {
        auto f = callee(a);
        if (!f) return;
        if (a.kind == ActionSpec::Kind::link && a.text.find('.') != std::string::npos) caller = a.text;
        attached.push_back({a.kind == ActionSpec::Kind::ret, *f, caller, c, root});
    }
    static void data_in(const Hml& h, std::vector<Cond>& out) {
        if (h.kind == Hml::Kind::data) out.push_back(h.data);
        if (h.kind == Hml::Kind::conjunction)
            for (const auto& k : h.kids) data_in(k, out);
    }
    void walk(const Hml& h, const Hml& root) {
        switch (h.kind) {
            case Hml::Kind::declare: {
                const auto& a0 = h.args[0].action;
                for (std::size_t i = 0; i < h.args.size(); ++i) {
                    const auto& a = h.args[i].action;
                    if (auto f = callee(a)) mention(*f);
                    if (a.kind == ActionSpec::Kind::link && a.text.find('.') != std::string::npos)
                        links.push_back({a.text, a.to, root});
                    // a `where` is a requirement only on the target of an inclusion (its data is the
                    // includer's call); elsewhere it selects the events the clause is about
                    if (!h.args[i].where || i != 1 || !inclusion_templates.contains(h.name)) continue;
                    std::optional<std::string> caller;
                    if (a0.kind == ActionSpec::Kind::call && a0.text.find('.') != std::string::npos) caller = a0.text;
                    attach(a, *h.args[i].where, root, caller);
                }
                if (h.args.size() == 2) {
                    const auto f0 = callee(a0), f1 = callee(h.args[1].action);
                    if (f0 && f1 && a0.kind == ActionSpec::Kind::call && h.args[1].action.kind == ActionSpec::Kind::call) {
                        if (inclusion_templates.contains(h.name)) inclusions.push_back({*f0, *f1, root});
                        if (order_templates.contains(h.name)) {
                            if (h.name == "ChainPrecedence") orders.push_back({*f1, *f0, root});
                            else orders.push_back({*f0, *f1, root});
                        }
                    }
                }
                break;
            }
            case Hml::Kind::diamond:
            case Hml::Kind::box:
                if (!h.any && !h.complement && h.actions.size() == 1) {
                    const auto& a = h.actions[0];
                    if (auto f = callee(a)) mention(*f);
                    if (h.kind == Hml::Kind::diamond && a.kind == ActionSpec::Kind::link && a.text.find('.') != std::string::npos)
                        links.push_back({a.text, a.to, root});
                    std::vector<Cond> ds;
                    data_in(h.kids[0], ds);
                    for (const auto& d : ds) attach(a, d, root);
                }
                break;
            default: break;
        }
        for (const auto& k : h.kids) walk(k, root);
    }
};

std::string interval_text(const Interval& r) {
    auto bound = [](const mdf::absint::Bound& b, bool lo) {
        if (!b.finite()) return std::string(lo ? "-inf" : "inf");
        return b.value.to_string().find('/') == std::string::npos ? b.value.to_string() : std::to_string(b.value.to_double());
    };
    return std::string(r.lo().open ? "(" : "[") + bound(r.lo(), true) + ", " + bound(r.hi(), false) + (r.hi().open ? ")" : "]");
}

}  // namespace

// ================================================================ printing (the concrete syntax)

namespace {
/// e is Type.Ctor: the test of a tag (a builtin compared with 1)
bool is_tag_test(const Cond& c) {
    return c.kind == Cond::Kind::compare && c.op == "==" && c.sides.size() == 2 && c.sides[0].kind == Expr::Kind::apply && c.sides[0].ext &&
           c.sides[0].ext->builtin == mdf::Extern::Builtin::test && !c.sides[0].kids.empty();
}

std::string expr_text(const Expr& e) {
    switch (e.kind) {
        case Expr::Kind::number: {
            const auto s = e.value.to_string();
            if (s.find('/') == std::string::npos) return s;
            return "(" + s.substr(0, s.find('/')) + " / " + s.substr(s.find('/') + 1) + ")";
        }
        case Expr::Kind::target: return e.target.to_string();
        case Expr::Kind::neg: return "-" + expr_text(e.kids[0]);
        case Expr::Kind::binary: {
            // 0 - t is written -t
            if (e.op == '-' && e.kids[0].kind == Expr::Kind::number && e.kids[0].value.sign() == 0) return "-" + expr_text(e.kids[1]);
            return "(" + expr_text(e.kids[0]) + " " + e.op + " " + expr_text(e.kids[1]) + ")";
        }
        case Expr::Kind::apply: {
            if (e.ext && e.ext->builtin != mdf::Extern::Builtin::none) {
                std::vector<std::string> as;
                for (const auto& k : e.kids) as.push_back(expr_text(k));
                return mdf::data::show(*e.ext, as);
            }
            std::string a;
            for (const auto& k : e.kids) a += (a.empty() ? "" : ", ") + expr_text(k);
            return e.target.name + "(" + a + ")";
        }
    }
    return "";
}
std::string cond_text(const Cond& c) {
    switch (c.kind) {
        case Cond::Kind::tt: return "true";
        case Cond::Kind::ff: return "false";
        case Cond::Kind::compare:
            if (is_tag_test(c)) return expr_text(c.sides[0].kids[0]) + " is " + c.sides[0].ext->tag;
            return expr_text(c.sides[0]) + " " + c.op + " " + expr_text(c.sides[1]);
        case Cond::Kind::member: return expr_text(c.sides[0]) + " in " + interval_text(c.range);
        case Cond::Kind::negation: return "!(" + cond_text(c.kids[0]) + ")";
        case Cond::Kind::conjunction:
        case Cond::Kind::disjunction: {
            std::string s;
            for (const auto& k : c.kids) s += (s.empty() ? "" : c.kind == Cond::Kind::conjunction ? " && " : " || ") + cond_text(k);
            return "(" + s + ")";
        }
    }
    return "";
}
std::string strip(const std::string& s) {  // the outer parentheses of a condition in if/while
    return s.size() > 1 && s.front() == '(' && s.back() == ')' ? s.substr(1, s.size() - 2) : s;
}
void stmt_text(const Statement& s, int ind, std::ostringstream& o);
/// the statements of a block; ok := defined f(…) followed by x := checked f(…) is written as the
/// language writes it, `x, ok := f(…);`
void stmts_text(const std::vector<Statement>& b, int ind, std::ostringstream& o) {
    auto builtin_of = [](const Statement& s, mdf::Extern::Builtin k) -> const Expr* {
        if (s.kind != Statement::Kind::assign || !s.target || s.value.kind != Expr::Kind::apply || !s.value.ext || s.value.ext->builtin != k ||
            s.value.kids.size() != 1)
            return nullptr;
        return &s.value.kids[0];
    };
    for (std::size_t i = 0; i < b.size(); ++i) {
        if (i + 1 < b.size())
            if (const Expr* d = builtin_of(b[i], mdf::Extern::Builtin::defined))
                if (const Expr* c = builtin_of(b[i + 1], mdf::Extern::Builtin::checked); c && expr_text(*c) == expr_text(*d)) {
                    o << std::string(static_cast<std::size_t>(ind), ' ') << b[i + 1].target->to_string() << ", " << b[i].target->to_string() << " := " << expr_text(*c)
                      << ";\n";
                    ++i;
                    continue;
                }
        stmt_text(b[i], ind, o);
    }
}
void stmt_text(const Statement& s, int ind, std::ostringstream& o) {
    const std::string pad(static_cast<std::size_t>(ind), ' ');
    auto block = [&](const std::vector<Statement>& b) { stmts_text(b, ind + 2, o); };
    switch (s.kind) {
        case Statement::Kind::skip: o << pad << "skip;\n"; break;
        case Statement::Kind::assign: o << pad << s.target->to_string() << " := " << expr_text(s.value) << ";\n"; break;
        case Statement::Kind::invoke: {
            const auto& v = *s.invocation;
            o << pad << (s.target ? s.target->to_string() + " := " : "");
            std::string a;
            if (v.probe) {
                for (const auto& [n, e] : v.named) a += (a.empty() ? "" : ", ") + n + " = " + expr_text(e);
                o << "probe \"" << v.function << "\"(" << a << ");\n";
            } else {
                for (const auto& e : v.args) a += (a.empty() ? "" : ", ") + expr_text(e);
                o << "call " << v.service << "." << v.function << "(" << a << ");\n";
            }
            break;
        }
        case Statement::Kind::ite:
            o << pad << "if (" << strip(cond_text(s.cond)) << ") {\n";
            block(s.body);
            if (!s.otherwise.empty()) {
                o << pad << "} else {\n";
                block(s.otherwise);
            }
            o << pad << "}\n";
            break;
        case Statement::Kind::loop:
            o << pad << "while (" << strip(cond_text(s.cond)) << ") {\n";
            block(s.body);
            o << pad << "}\n";
            break;
        case Statement::Kind::atomic:
            o << pad << "atomic {\n";
            block(s.body);
            o << pad << "}\n";
            break;
        case Statement::Kind::ret: o << pad << "return " << expr_text(s.value) << ";\n"; break;
    }
}
}  // namespace

std::string print(const FunctionDecl& f, int indent) {
    std::ostringstream o;
    const std::string pad(static_cast<std::size_t>(indent), ' ');
    o << pad << "function " << f.name << "(";
    for (std::size_t i = 0; i < f.params.size(); ++i) {
        const auto& p = f.params[i];
        o << (i ? ", " : "") << p.name << " : "
          << (p.concept_name ? "concept \"" + *p.concept_name + "\"" : !p.datatype.empty() ? p.datatype : std::string(onto::to_string(p.type)));
    }
    o << ")";
    if (f.result_type) o << " -> " << (f.result_datatype.empty() ? std::string(onto::to_string(*f.result_type)) : f.result_datatype);
    o << "\n";
    for (const auto& c : f.contract) {
        o << pad << "  ";
        switch (c.kind) {
            case ContractItem::Kind::requires_: o << "requires " << c.name << " in " << interval_text(c.range) << (c.exact ? " exact" : ""); break;
            case ContractItem::Kind::ensures: o << "ensures result in " << interval_text(c.range); break;
            case ContractItem::Kind::bounds: o << "bounds " << c.name << " in " << interval_text(c.range); break;
        }
        o << ";\n";
    }
    if (!f.has_body) {
        o << pad << "  ;\n";
        return o.str();
    }
    o << pad << "{\n";
    stmts_text(f.body, indent + 2, o);
    o << pad << "}\n";
    return o.str();
}

std::string print(const Location& l) {
    std::ostringstream o;
    if (l.variables.empty()) return "location " + l.name + ";\n";
    o << "location " << l.name << " {\n";
    for (const auto& v : l.variables) {
        o << "  var " << v.name << " : " << (v.datatype.empty() ? std::string(onto::to_string(v.type)) : v.datatype);
        if (v.init) o << " = " << expr_text(number(*v.init));
        if (!v.init_data.empty()) o << " = " << v.init_data;
        if (v.range) o << " in " << interval_text(*v.range) << (v.exact ? " exact" : "");
        o << ";\n";
    }
    o << "}\n";
    return o.str();
}

std::string print(const Service& s) {
    std::ostringstream o;
    o << "service " << s.name << " at " << s.location << (s.ontology ? " ontology \"" + *s.ontology + "\"" : "") << " {\n";
    for (const auto& [n, t] : s.locals) {
        const auto d = s.local_datatypes.find(n);
        o << "  local " << n << " : " << (d != s.local_datatypes.end() ? d->second : std::string(onto::to_string(t))) << ";\n";
    }
    for (const auto& [n, c] : s.records) o << "  record " << n << " : \"" << c << "\";\n";
    for (const auto& f : s.functions) o << print(f, 2);
    o << "}\n";
    return o.str();
}

std::string Decision::to_string(const Specification& s) const {
    if (kind == Kind::created_location) return "location " + (target ? target->name : "?") + " created for the variables of the requirements";
    if (kind == Kind::created_variable)
        return "variable " + target->to_string() + " created, = " + expr_text(*expr) + (range ? " in " + interval_text(*range) : std::string());
    if (kind == Kind::created_service) return "service " + in.owner(s).name + " created at " + in.owner(s).location;
    const auto& f = in.in(s);
    const std::string where = in.owner(s).name + "." + f.name;
    const std::string callee_ = callee ? callee->owner(s).name + "." + callee->in(s).name : "";
    switch (kind) {
        case Kind::created_location:
        case Kind::created_variable:
        case Kind::created_service: return "";
        case Kind::created_function: return where + " created (its API derived from the requirements)";
        case Kind::caller: return where + " calls " + callee_ + (requirement ? "   (from " + requirement->to_string() + ")" : "");
        case Kind::argument: return where + ": " + callee_ + "(" + target->to_string() + " = " + expr_text(*expr) + ")";
        case Kind::input: return where + ": " + callee_ + "(" + target->to_string() + ") free: received as the new parameter " + expr_text(*expr);
        case Kind::guard: return where + ": calls " + callee_ + " only if " + strip(cond_text(*guard));
        case Kind::ghost: return where + ": old(" + target->to_string() + ") kept in " + expr_text(*expr);
        case Kind::update: return where + ": " + target->to_string() + " := " + expr_text(*expr);
        case Kind::result: return where + ": returns " + expr_text(*expr);
        case Kind::precondition: return where + ": requires " + target->to_string() + " in " + range->to_string() + "   (passed to " + callee->owner(s).name + "." + callee->in(s).name + ")";
    }
    return "";
}

std::string Failure::to_string(const Specification& s) const {
    std::string where = in ? in->owner(s).name + "." + in->in(s).name + ": " : "";
    switch (kind) {
        case Kind::no_location: return where + "no location for the service " + (target ? target->name : "?");
        case Kind::no_caller: return where + "nothing calls it, and no user invokes it";
        case Kind::cycle: return where + "the order of its calls is cyclic";
        case Kind::unsatisfiable: return where + "no data satisfies " + (cond ? cond_text(*cond) : std::string("the conditions")) + (act ? " on " + act->to_string() : "");
        case Kind::invisible: return where + (cond ? cond_text(*cond) : std::string("a condition")) + " needs variables it cannot see";
        case Kind::fixed_api: return where + "the parameter " + (target ? target->to_string() : "?") + (act ? " of " + act->to_string() : "") + " is free, and its API is fixed";
        case Kind::unknown_function: return where + (act ? act->to_string() : std::string("a call")) + ": no such service";
    }
    return "";
}

// ================================================================ the generator

bool needs_synthesis(const Specification& s) {
    for (const auto& sv : s.services)
        for (const auto& f : sv.functions)
            if (!f.has_body) return true;
    // a model only (no services, no users): its graphs and traces, nothing to deploy
    if (s.services.empty() && s.intents.empty()) return false;
    Reading r;
    for (const auto& p : s.properties)
        if (!p.deadlockfree) r.walk(p.formula, p.formula);
    for (const auto& e : s.equations) r.walk(e.body, e.body);
    std::set<std::string> declared, services;
    for (const auto& sv : s.services) {
        services.insert(sv.name);
        for (const auto& f : sv.functions) declared.insert(sv.name + "." + f.name);
    }
    for (const auto& f : r.mentioned)
        if (!declared.contains(f)) return true;
    for (const auto& i : s.intents)
        if (!declared.contains(i.service + "." + i.function)) return true;
    return false;
}

namespace {

}  // namespace

Synthesis synthesise(const Specification& in) {
    Synthesis out;
    out.spec = in;
    Specification& s = out.spec;
    Reading r;
    for (const auto& p : s.properties)
        if (!p.deadlockfree) r.walk(p.formula, p.formula);
    for (const auto& e : s.equations) r.walk(e.body, e.body);
    for (const auto& w : s.pathways)
        if (w.kind == Pathway::Kind::require) r.walk(w.formula(), w.formula());
    for (const auto& i : s.intents) r.mention(i.service + "." + i.function);

    // ------------------------------------------------ the locations and their variables: from the requirements
    // X.v with X neither a service nor a user is a variable of the location X.  Its initial value comes
    // from a property that is a data condition (it holds at the start: X.v == k); its invariant from a
    // property `always { … }` (X.v in [a, b], X.v >= a, X.v <= b) -- both are then verified as well
    {
        std::set<std::string> not_locations;
        for (const auto& sv : s.services) not_locations.insert(sv.name);
        for (const auto& e : r.mentioned) not_locations.insert(endpoint_service(e));
        for (const auto& i : s.intents) not_locations.insert(i.name);
        std::vector<std::pair<std::string, std::string>> vars;  // (location, variable), in order of mention
        auto note = [&](const std::string& l, const std::string& v) {
            if (std::find(vars.begin(), vars.end(), std::make_pair(l, v)) == vars.end()) vars.emplace_back(l, v);
        };
        std::function<void(const Expr&)> ex = [&](const Expr& x) {
            if (x.kind == Expr::Kind::target && x.target.path.size() == 2 && !not_locations.contains(x.target.path[0]))
                note(x.target.path[0], x.target.path[1]);
            for (const auto& k : x.kids) ex(k);
        };
        std::function<void(const Cond&)> cd = [&](const Cond& c) {
            for (const auto& x : c.sides) ex(x);
            for (const auto& k : c.kids) cd(k);
        };
        std::function<void(const Hml&)> hm = [&](const Hml& h) {
            if (h.kind == Hml::Kind::data) cd(h.data);
            for (const auto& a : h.args)
                if (a.where) cd(*a.where);
            for (const auto& k : h.kids) hm(k);
        };
        for (const auto& p : s.properties)
            if (!p.deadlockfree) hm(p.formula);
        for (const auto& e : s.equations) hm(e.body);
        // the locations of the services, even without variables
        for (const auto& sv : s.services)
            if (std::none_of(s.locations.begin(), s.locations.end(), [&](const Location& l) { return l.name == sv.location; }) &&
                std::none_of(vars.begin(), vars.end(), [&](const auto& x) { return x.first == sv.location; }))
                vars.emplace_back(sv.location, "");
        // the initial values and the invariants
        std::map<std::string, Q> init;
        std::map<std::string, Interval> range;
        auto qualified_of = [](const Expr& x) -> std::optional<std::string> {
            if (x.kind == Expr::Kind::target && x.target.path.size() == 2) return x.target.path[0] + "." + x.target.path[1];
            return std::nullopt;
        };
        auto number_of = [](const Expr& x) -> std::optional<Q> {
            if (x.kind == Expr::Kind::number) return x.value;
            if (x.kind == Expr::Kind::neg && x.kids[0].kind == Expr::Kind::number) return -x.kids[0].value;
            return std::nullopt;
        };
        auto conjuncts = [](const Cond& c) {
            std::vector<const Cond*> out;
            std::function<void(const Cond&)> go = [&](const Cond& x) {
                if (x.kind == Cond::Kind::conjunction)
                    for (const auto& k : x.kids) go(k);
                else out.push_back(&x);
            };
            go(c);
            return out;
        };
        auto meet = [&](const std::string& v, const Interval& i) { range[v] = range.contains(v) ? range[v].meet(i) : i; };
        for (const auto& p : s.properties) {
            if (p.deadlockfree) continue;
            if (p.formula.kind == Hml::Kind::data)
                for (const Cond* c : conjuncts(p.formula.data))
                    if (c->kind == Cond::Kind::compare && c->op == "==")
                        if (auto v = qualified_of(c->sides[0]))
                            if (auto k = number_of(c->sides[1])) init.emplace(*v, *k);
            if (p.formula.kind == Hml::Kind::always && p.formula.kids[0].kind == Hml::Kind::data)
                for (const Cond* c : conjuncts(p.formula.kids[0].data)) {
                    if (c->kind == Cond::Kind::member)
                        if (auto v = qualified_of(c->sides[0])) meet(*v, c->range);
                    if (c->kind == Cond::Kind::compare)
                        if (auto v = qualified_of(c->sides[0]))
                            if (auto k = number_of(c->sides[1])) {
                                if (c->op == ">=") meet(*v, Interval::at_least(*k));
                                if (c->op == "<=") meet(*v, Interval::at_most(*k));
                            }
                }
        }
        for (const auto& [l, v] : vars) {
            auto it = std::find_if(s.locations.begin(), s.locations.end(), [&](const Location& x) { return x.name == l; });
            if (it == s.locations.end()) {
                s.locations.push_back(Location{l, {}});
                it = s.locations.end() - 1;
                Decision d;
                d.kind = Decision::Kind::created_location;
                d.target = name_(l);
                out.decisions.push_back(d);
            }
            if (v.empty() || std::any_of(it->variables.begin(), it->variables.end(), [&](const Variable& x) { return x.name == v; })) continue;
            Variable var_;
            var_.name = v;
            var_.type = onto::NativeType::INTEGER;
            const std::string q = l + "." + v;
            var_.init = init.contains(q) ? init.at(q) : Q();
            if (range.contains(q)) {
                var_.range = range.at(q);
                var_.exact = true;
            }
            it->variables.push_back(var_);
            Decision d;
            d.kind = Decision::Kind::created_variable;
            d.target = qualified(q);
            d.expr = number(*var_.init);
            d.range = var_.range;
            out.decisions.push_back(d);
        }
    }

    auto find = [&](const std::string& e) -> std::optional<FunctionRef> {
        for (std::size_t i = 0; i < s.services.size(); ++i)
            if (s.services[i].name == endpoint_service(e))
                for (std::size_t j = 0; j < s.services[i].functions.size(); ++j)
                    if (s.services[i].functions[j].name == endpoint_function(e)) return FunctionRef{i, j};
        return std::nullopt;
    };
    auto service_index = [&](const std::string& n) -> std::optional<std::size_t> {
        for (std::size_t i = 0; i < s.services.size(); ++i)
            if (s.services[i].name == n) return i;
        return std::nullopt;
    };
    auto location_of = [&](const std::string& n) -> Location* {
        for (auto& l : s.locations)
            if (l.name == n) return &l;
        return nullptr;
    };

    // ------------------------------------------------ the records the rules use: S.f.p.F (p a record of S.f)
    // the fields of each, in order of mention; its concept: p capitalised (an ontology inferred
    // for the service, as the fields its code reads and writes -- these)
    std::map<std::string, std::vector<std::string>> fields_of;  // "S.f.p" ↦ its fields
    {
        std::function<void(const Expr&)> ex = [&](const Expr& x) {
            if (x.kind == Expr::Kind::target && x.target.path.size() == 4 && x.target.path[2] != "result") {
                auto& v = fields_of[x.target.path[0] + "." + x.target.path[1] + "." + x.target.path[2]];
                if (std::find(v.begin(), v.end(), x.target.path[3]) == v.end()) v.push_back(x.target.path[3]);
            }
            for (const auto& k : x.kids) ex(k);
        };
        std::function<void(const Cond&)> cd = [&](const Cond& c) {
            for (const auto& x : c.sides) ex(x);
            for (const auto& k : c.kids) cd(k);
        };
        for (const auto& a : r.attached) cd(a.cond);
        std::function<void(const Hml&)> hm = [&](const Hml& h) {
            if (h.kind == Hml::Kind::data) cd(h.data);
            for (const auto& a : h.args)
                if (a.where) cd(*a.where);
            for (const auto& k : h.kids) hm(k);
        };
        for (const auto& p : s.properties)
            if (!p.deadlockfree) hm(p.formula);
    }
    auto concept_of = [](const std::string& p) {
        std::string c = p;
        if (!c.empty()) c[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(c[0])));
        return c;
    };

    // ------------------------------------------------ the functions to create (and their services)
    std::set<std::string> to_generate;
    for (const auto& sv : s.services)
        for (const auto& f : sv.functions)
            if (!f.has_body) to_generate.insert(sv.name + "." + f.name);
    for (const auto& e : r.mentioned) {
        if (find(e)) continue;
        const std::string sn = endpoint_service(e);
        if (!service_index(sn)) {
            // a new service: at the location whose variables its returns mention, or one of its own
            std::string loc;
            for (const auto& a : r.attached)
                if (a.on_return && endpoint_service(a.function) == sn) {
                    std::map<std::string, std::set<double>> unused;
                    std::function<void(const Expr&)> walk = [&](const Expr& x) {
                        if (x.kind == Expr::Kind::target && x.target.path.size() == 2 && !service_index(x.target.path[0]) &&
                            x.target.path[0] != sn && loc.empty())
                            loc = x.target.path[0];
                        for (const auto& k : x.kids) walk(k);
                    };
                    std::function<void(const Cond&)> wc = [&](const Cond& c) {
                        for (const auto& x : c.sides) walk(x);
                        for (const auto& k : c.kids) wc(k);
                    };
                    wc(a.cond);
                }
            if (loc.empty()) loc = sn + "Home";
            if (!location_of(loc)) {
                s.locations.push_back(Location{loc, {}});
                Decision d;
                d.kind = Decision::Kind::created_location;
                d.target = name_(loc);
                out.decisions.push_back(d);
            }
            Service sv;
            sv.name = sn;
            sv.location = loc;
            s.services.push_back(sv);
            Decision d;
            d.kind = Decision::Kind::created_service;
            d.in = FunctionRef{s.services.size() - 1, 0};
            out.decisions.push_back(d);  // (refers to the service: its function index is ignored)
        }
        FunctionDecl f;
        f.name = endpoint_function(e);
        f.has_body = false;
        // the API: the parameters its conditions own, the result if anything mentions it
        std::vector<std::string> params;
        bool result = false;
        std::function<void(const Expr&)> scan = [&](const Expr& x) {
            if (x.kind == Expr::Kind::target && x.target.path.size() == 4 && x.target.path[0] == endpoint_service(e) &&
                x.target.path[1] == f.name && x.target.path[2] != "result" &&
                std::find(params.begin(), params.end(), x.target.path[2]) == params.end())
                params.push_back(x.target.path[2]);  // a record (its fields: fields_of)
            if (x.kind == Expr::Kind::target && x.target.path.size() == 3 && x.target.path[0] == endpoint_service(e) &&
                x.target.path[1] == f.name) {
                if (x.target.path[2] == "result") result = true;
                else if (std::find(params.begin(), params.end(), x.target.path[2]) == params.end()) params.push_back(x.target.path[2]);
            }
            for (const auto& k : x.kids) scan(k);
        };
        std::function<void(const Cond&)> scan_c = [&](const Cond& c) {
            for (const auto& x : c.sides) scan(x);
            for (const auto& k : c.kids) scan_c(k);
        };
        for (const auto& a : r.attached) scan_c(a.cond);
        for (const auto& p : params)
            f.params.push_back(Parameter{p, onto::NativeType::INTEGER,
                                         fields_of.contains(e + "." + p) ? std::optional<std::string>(concept_of(p)) : std::nullopt});
        for (const auto& i : s.intents)  // a user's data: as many parameters as values
            if (i.service + "." + i.function == e)
                while (f.params.size() < i.data.size()) f.params.push_back(Parameter{"arg" + std::to_string(f.params.size() + 1), onto::NativeType::INTEGER, std::nullopt});
        // `always [call S.f] { S.f.p in I && … }` on every call: p's precondition, the contract the
        // analyses assume (a property alone is checked on the runs, not assumed of every client)
        std::function<void(const Cond&)> requires_of = [&](const Cond& c) {
            if (c.kind == Cond::Kind::conjunction)
                for (const auto& k : c.kids) requires_of(k);
            if (c.kind != Cond::Kind::member || c.sides.size() != 1 || c.sides[0].kind != Expr::Kind::target) return;
            const Target& t = c.sides[0].target;
            if (t.path.size() != 3 || t.path[0] != endpoint_service(e) || t.path[1] != f.name) return;
            if (std::none_of(f.params.begin(), f.params.end(), [&](const Parameter& x) { return x.name == t.path[2] && !x.concept_name; })) return;
            if (std::any_of(f.contract.begin(), f.contract.end(), [&](const ContractItem& x) { return x.kind == ContractItem::Kind::requires_ && x.name == t.path[2]; }))
                return;
            ContractItem ci;
            ci.kind = ContractItem::Kind::requires_;
            ci.name = t.path[2];
            ci.range = c.range;
            ci.exact = true;
            f.contract.push_back(ci);
        };
        for (const auto& a : r.attached)
            if (!a.on_return && !a.caller && a.function == e) requires_of(a.cond);
        if (result) f.result_type = onto::NativeType::INTEGER;
        s.services[*service_index(sn)].functions.push_back(f);
        to_generate.insert(e);
        Decision d;
        d.kind = Decision::Kind::created_function;
        d.in = *find(e);
        out.decisions.push_back(d);
    }

    // ------------------------------------------------ who calls whom
    std::set<std::string> entries;
    for (const auto& i : s.intents) entries.insert(i.service + "." + i.function);
    std::map<std::string, std::vector<std::pair<std::string, Hml>>> callers;  // callee ↦ callers
    for (const auto& l : r.links) callers[l.to].emplace_back(l.from, l.requirement);
    // depth from the entries, over the links and every inclusion
    std::map<std::string, std::size_t> depth;
    {
        std::deque<std::string> q;
        for (const auto& e : entries) {
            depth[e] = 0;
            q.push_back(e);
        }
        while (!q.empty()) {
            const auto f = q.front();
            q.pop_front();
            auto next = [&](const std::string& g) {
                if (!depth.contains(g)) {
                    depth[g] = depth[f] + 1;
                    q.push_back(g);
                }
            };
            for (const auto& l : r.links)
                if (l.from == f) next(l.to);
            for (const auto& l : r.inclusions)
                if (l.from == f) next(l.to);
        }
    }
    for (const auto& e : r.mentioned) {
        if (callers.contains(e) || entries.contains(e)) continue;
        std::size_t best = SIZE_MAX;
        for (const auto& l : r.inclusions)
            if (l.to == e && depth.contains(l.from)) best = std::min(best, depth.at(l.from));
        for (const auto& l : r.inclusions)
            if (l.to == e && depth.contains(l.from) && depth.at(l.from) == best) {
                auto& v = callers[e];
                if (std::none_of(v.begin(), v.end(), [&](const auto& x) { return x.first == l.from; })) v.emplace_back(l.from, l.requirement);
            }
    }
    // the callees of each function, in order of first mention
    std::map<std::string, std::vector<std::string>> callees;
    for (const auto& e : r.mentioned)
        for (const auto& [c, req] : callers[e]) {
            auto& v = callees[c];
            if (std::find(v.begin(), v.end(), e) == v.end()) v.push_back(e);
        }
    for (const auto& e : to_generate)
        if (!entries.contains(e) && callers[e].empty()) {
            // maybe called by hand-written code
            bool called = false;
            std::function<void(const std::vector<Statement>&)> look = [&](const std::vector<Statement>& b) {
                for (const auto& st : b) {
                    if (st.invocation && !st.invocation->probe && st.invocation->service + "." + st.invocation->function == e) called = true;
                    look(st.body);
                    look(st.otherwise);
                }
            };
            for (const auto& sv : s.services)
                for (const auto& f : sv.functions) look(f.body);
            if (!called) out.failures.push_back(Failure{Failure::Kind::no_caller, find(e), std::nullopt, std::nullopt, std::nullopt});
        }

    // ------------------------------------------------ the frames: what each function's return conditions keep old(x) of
    std::map<std::string, std::set<std::string>> writes;
    for (const auto& a : r.attached) {
        if (!a.on_return) continue;
        std::function<void(const Expr&)> scan = [&](const Expr& x) {
            if (x.kind == Expr::Kind::apply && x.target.name == "old" && x.kids.size() == 1 && x.kids[0].kind == Expr::Kind::target)
                writes[a.function].insert(x.kids[0].target.to_string());
            for (const auto& kk : x.kids) scan(kk);
        };
        std::function<void(const Cond&)> sc = [&](const Cond& c) {
            for (const auto& x : c.sides) scan(x);
            for (const auto& kk : c.kids) sc(kk);
        };
        sc(a.cond);
    }

    // ------------------------------------------------ the bodies
    for (const auto& e : r.mentioned) {
        if (!to_generate.contains(e)) continue;
        const FunctionRef ref = *find(e);
        Service& sv = s.services[ref.service];
        FunctionDecl& f = sv.functions[ref.function];
        bool fixed = false;  // declared (without a body): its API is fixed; created: open
        for (const auto& osv : in.services)
            if (osv.name == sv.name)
                for (const auto& of : osv.functions)
                    if (of.name == f.name) fixed = true;
        const Location* loc = location_of(sv.location);
        std::set<std::string> shared;  // the location's variables (qualified)
        // what the function sees: qualified name ↦ its name in the body
        std::map<std::string, std::string> rename;
        for (const auto& p : f.params) {
            rename[e + "." + p.name] = p.name;
            if (p.concept_name && fields_of.contains(e + "." + p.name))
                for (const auto& F : fields_of.at(e + "." + p.name)) rename[e + "." + p.name + "." + F] = p.name + "." + F;
        }
        for (const auto& [n, t] : sv.locals) rename[sv.name + "." + n] = n;
        if (loc)
            for (const auto& v : loc->variables) {
                rename[loc->name + "." + v.name] = v.name;
                shared.insert(loc->name + "." + v.name);
            }
        auto local = [&](const std::string& n, onto::NativeType t = onto::NativeType::INTEGER) {
            if (std::none_of(sv.locals.begin(), sv.locals.end(), [&](const auto& x) { return x.first == n; })) sv.locals.emplace_back(n, t);
            return n;
        };
        std::vector<Statement> body, ghosts, late;
        std::size_t k = 0;
        // old(x): x when this function is called, kept in a ghost local captured (atomically) at its start;
        // for a variable the function writes (its frame), captured in the atomic update instead: the
        // read-modify-write is then one step, and no concurrent update is lost
        auto ghost = [&](const std::string& v, bool in_update = false) -> bool {
            const auto ox = old_of(v);
            if (!ox) return true;
            if (rename.contains(v)) return true;
            const std::string x = *ox;
            if (!rename.contains(x)) return false;
            const auto g = local(f.name + "_old_" + sanitize(x));
            (in_update ? late : ghosts).push_back(assign(g, var(rename.at(x))));
            rename[v] = g;
            Decision d;
            d.kind = Decision::Kind::ghost;
            d.in = ref;
            d.target = qualified(x);
            d.expr = var(g);
            out.decisions.push_back(d);
            return true;
        };
        // the order of the calls
        std::vector<std::string> cs = callees[e];
        {
            std::vector<std::string> sorted;
            std::set<std::string> placed;
            while (sorted.size() < cs.size()) {
                bool progress = false;
                for (const auto& c : cs) {
                    if (placed.contains(c)) continue;
                    bool ready = true;
                    for (const auto& o : r.orders)
                        if (o.to == c && o.from != c && std::find(cs.begin(), cs.end(), o.from) != cs.end() && !placed.contains(o.from)) ready = false;
                    if (ready) {
                        sorted.push_back(c);
                        placed.insert(c);
                        progress = true;
                        break;
                    }
                }
                if (!progress) {
                    out.failures.push_back(Failure{Failure::Kind::cycle, ref, std::nullopt, std::nullopt, std::nullopt});
                    break;
                }
            }
            if (sorted.size() == cs.size()) cs = sorted;
        }
        // the results this function's conditions refer to: on its return, on its calls
        std::set<std::string> referred;
        for (const auto& a : r.attached) {
            const bool mine = a.on_return ? a.function == e
                                          : std::find(cs.begin(), cs.end(), a.function) != cs.end() && (!a.caller || *a.caller == e);
            if (!mine) continue;
            std::function<void(const Expr&)> scan = [&](const Expr& x) {
                if (x.kind == Expr::Kind::target && x.target.path.size() == 3 && x.target.path[2] == "result")
                    referred.insert(x.target.path[0] + "." + x.target.path[1]);
                for (const auto& kk : x.kids) scan(kk);
            };
            std::function<void(const Cond&)> sc = [&](const Cond& c) {
                for (const auto& x : c.sides) scan(x);
                for (const auto& kk : c.kids) sc(kk);
            };
            sc(a.cond);
        }
        std::optional<std::string> last_result;
        std::string last_with_result;  // the result a function returns when nothing else fixes it
        for (const auto& c : cs)
            if (const auto cr = find(c); cr && s.services[cr->service].functions[cr->function].result_type) last_with_result = c;
        for (const auto& c : cs) {
            const auto cref = find(c);
            if (!cref) {
                ActionSpec a;
                a.kind = ActionSpec::Kind::call;
                a.text = c;
                out.failures.push_back(Failure{Failure::Kind::unknown_function, ref, a, std::nullopt, std::nullopt});
                continue;
            }
            const FunctionDecl& g = s.services[cref->service].functions[cref->function];
            {
                Decision d;
                d.kind = Decision::Kind::caller;
                d.in = ref;
                d.callee = cref;
                for (const auto& [from, req] : callers[c])
                    if (from == e) d.requirement = req;
                out.decisions.push_back(d);
            }
            // the conditions on this call: for any caller, and for this one
            std::vector<Cond> conds;
            for (const auto& a : r.attached)
                if (!a.on_return && a.function == c && (!a.caller || *a.caller == e)) conds.push_back(de_old(a.cond));
            std::vector<Polyhedron> pieces{Polyhedron::top()};
            for (const auto& cd : conds) {
                auto p = poly::pieces(cd);
                if (!p) continue;  // not linear: not used to generate (still verified)
                std::vector<Polyhedron> next;
                for (const auto& x : pieces)
                    for (const auto& y : *p) {
                        auto m = x.meet(y);
                        if (!m.empty()) next.push_back(m);
                    }
                pieces = std::move(next);
            }
            if (pieces.empty()) {
                ActionSpec a;
                a.kind = ActionSpec::Kind::call;
                a.text = c;
                out.failures.push_back(Failure{Failure::Kind::unsatisfiable, ref, a, conj(conds), std::nullopt});
                continue;
            }
            const Polyhedron P = pieces[0];
            // old(x) on a call: x as the caller saw it at its own call -- a guard on it is not racy
            for (const auto& v : P.vars()) ghost(v);
            std::set<std::string> own;  // the callee's parameters and result
            for (const auto& p : g.params) {
                own.insert(c + "." + p.name);
                if (fields_of.contains(c + "." + p.name))
                    for (const auto& F : fields_of.at(c + "." + p.name)) own.insert(c + "." + p.name + "." + F);
            }
            own.insert(c + ".result");
            // the arguments
            std::vector<Expr> args;
            std::vector<Statement> fill;  // the records passed: filled field by field before the call
            // one argument: q's value from what the caller sees (an equality, a point, a bound), nullopt if none
            auto solve_for = [&](const std::string& q) -> std::optional<Expr> {
                std::set<std::string> drop;
                for (const auto& v : P.vars())
                    if (v != q && !rename.contains(v)) drop.insert(v);
                const Polyhedron Pq = P.forget(drop);
                std::optional<Expr> arg;
                for (const auto& eq : equalities(Pq))
                    if (eq.coef.contains(q) && !arg) arg = expression(solve(eq, q), rename);
                if (!arg && Pq.vars() == std::set<std::string>{q})
                    if (auto pt = Pq.point()) arg = number(pt->at(q));
                return arg;
            };
            for (const auto& p : g.params) {
                const std::string q = c + "." + p.name;
                if (p.concept_name && fields_of.contains(q)) {
                    // a record: the caller's own record of that name passed on, or a local one filled
                    std::optional<Expr> whole;
                    for (const auto& fp : f.params)
                        if (fp.name == p.name && fp.concept_name) whole = var(fp.name);
                    std::string rec;
                    if (!whole) {
                        rec = f.name + "_" + p.name + std::to_string(++k);
                        // the record's concept: the caller's own, when it declares an ontology -- one
                        // with every field the rules fill (the alignment maps it to the callee's);
                        // else the callee's (the caller's ontology, if any, is then inferred)
                        std::string concept_name = *p.concept_name;
                        if (sv.ontology)
                            for (const auto& o : s.ontologies)
                                if (o.name == *sv.ontology && !o.inferred) try {
                                        bool has = false;
                                        for (const auto& cd : onto::Ontology::parse(o.text).declarations()) {
                                            if (cd.name == concept_name) { has = true; break; }
                                        }
                                        if (has) break;
                                        for (const auto& cd : onto::Ontology::parse(o.text).declarations()) {
                                            bool all = true;
                                            for (const auto& F : fields_of.at(q))
                                                all = all && std::any_of(cd.fields.begin(), cd.fields.end(), [&](const auto& x) { return x.name == F; });
                                            if (all) { concept_name = cd.name; break; }
                                        }
                                    } catch (const std::exception&) {
                                    }
                        sv.records.emplace_back(rec, concept_name);
                    }
                    for (const auto& F : fields_of.at(q)) {
                        if (whole) break;
                        std::optional<Expr> v = solve_for(q + "." + F);
                        if (!v && rename.contains(e + "." + p.name + "." + F)) v = var(rename.at(e + "." + p.name + "." + F));
                        Decision d;
                        d.in = ref;
                        d.callee = cref;
                        d.target = qualified(p.name + "." + F);
                        d.from = P;
                        if (!v) {
                            if (fixed) {
                                ActionSpec a;
                                a.kind = ActionSpec::Kind::call;
                                a.text = c;
                                out.failures.push_back(Failure{Failure::Kind::fixed_api, ref, a, std::nullopt, qualified(p.name + "." + F)});
                                v = number(Q());
                            } else {  // an input of the caller
                                std::string n = p.name + "_" + F;
                                while (std::any_of(f.params.begin(), f.params.end(), [&](const Parameter& x) { return x.name == n; })) n += "_";
                                f.params.push_back(Parameter{n, onto::NativeType::INTEGER, std::nullopt});
                                rename[e + "." + n] = n;
                                v = var(n);
                                d.kind = Decision::Kind::input;
                            }
                        }
                        if (d.kind != Decision::Kind::input) d.kind = Decision::Kind::argument;
                        d.expr = *v;
                        out.decisions.push_back(d);
                        fill.push_back(assign(rec + "." + F, *v));
                    }
                    args.push_back(whole ? *whole : var(rec));
                    continue;
                }
                std::set<std::string> drop;
                for (const auto& v : P.vars())
                    if (v != q && !rename.contains(v)) drop.insert(v);
                const Polyhedron Pq = P.forget(drop);
                std::optional<Expr> arg;
                for (const auto& eq : equalities(Pq))
                    if (eq.coef.contains(q) && !arg) arg = expression(solve(eq, q), rename);
                if (!arg && Pq.vars() == std::set<std::string>{q}) {
                    if (auto pt = Pq.point()) arg = number(pt->at(q));
                }
                if (!arg) {
                    for (const auto& c2 : Pq.constraints()) {  // a bound in what it sees
                        if (arg || !c2.e.coef.contains(q) || c2.e.coef.at(q).sign() >= 0) continue;
                        Linear b = solve(Linear{c2.e.coef, c2.e.constant}, q);  // q ≥ b
                        if (c2.strict) b.constant = b.constant + Q(mdf::BigInt(1));
                        arg = expression(b, rename);
                    }
                }
                if (!arg && !P.vars().contains(q)) {  // unconstrained: the caller's variable of that name
                    for (const auto& [qual, n] : rename)
                        if (n == p.name) arg = var(n);
                }
                Decision d;
                d.in = ref;
                d.callee = cref;
                d.target = name_(p.name);
                d.from = P;
                if (!arg) {
                    if (fixed) {
                        ActionSpec a;
                        a.kind = ActionSpec::Kind::call;
                        a.text = c;
                        out.failures.push_back(Failure{Failure::Kind::fixed_api, ref, a, std::nullopt, name_(p.name)});
                        args.push_back(number(Q()));
                        continue;
                    }
                    std::string n = p.name;
                    while (std::any_of(f.params.begin(), f.params.end(), [&](const Parameter& x) { return x.name == n; })) n += "_";
                    f.params.push_back(Parameter{n, p.type, std::nullopt});
                    rename[e + "." + n] = n;
                    arg = var(n);
                    d.kind = Decision::Kind::input;
                } else {
                    d.kind = Decision::Kind::argument;
                }
                d.expr = *arg;
                out.decisions.push_back(d);
                args.push_back(*arg);
                // a parameter of an open API passed on as is: it inherits the callee's precondition
                if (!fixed && arg->kind == Expr::Kind::target && arg->target.path.size() == 1)
                    for (const auto& ci : g.contract)
                        if (ci.kind == ContractItem::Kind::requires_ && ci.name == p.name &&
                            std::any_of(f.params.begin(), f.params.end(), [&](const Parameter& x) { return x.name == arg->target.name; }) &&
                            std::none_of(f.contract.begin(), f.contract.end(), [&](const ContractItem& x) {
                                return x.kind == ContractItem::Kind::requires_ && x.name == arg->target.name;
                            })) {
                            ContractItem r2 = ci;
                            r2.name = arg->target.name;
                            f.contract.push_back(r2);
                            Decision dp;
                            dp.kind = Decision::Kind::precondition;
                            dp.in = ref;
                            dp.callee = cref;
                            dp.target = name_(arg->target.name);
                            dp.range = ci.range;
                            out.decisions.push_back(dp);
                        }
            }
            // the guard: what must hold besides the data passed
            const Polyhedron G = P.forget(own);
            std::optional<Cond> guard;
            bool on_shared = false;
            if (!G.constraints().empty()) {
                guard = condition(G, rename);
                if (!guard) {
                    out.failures.push_back(Failure{Failure::Kind::invisible, ref, std::nullopt, condition(G, [&] {
                                                       std::map<std::string, std::string> id;
                                                       for (const auto& v : G.vars()) id[v] = v;
                                                       return id;
                                                   }()),
                                                   std::nullopt});
                    continue;
                }
                for (const auto& v : G.vars()) on_shared = on_shared || shared.contains(v);
                Decision d;
                d.kind = Decision::Kind::guard;
                d.in = ref;
                d.callee = cref;
                d.guard = guard;
                d.from = G;
                out.decisions.push_back(d);
            }
            std::optional<std::string> keep;
            if (g.result_type && (referred.contains(c) || (f.result_type && c == last_with_result))) {
                keep = local(f.name + "_r" + std::to_string(++k), *g.result_type);
                rename[c + ".result"] = *keep;
                last_result = keep;
            }
            Statement invoke = call(keep, endpoint_service(c), endpoint_function(c), args);
            body.insert(body.end(), fill.begin(), fill.end());
            if (!guard) {
                body.push_back(invoke);
            } else if (!on_shared) {
                body.push_back(ite(*guard, {invoke}));
            } else {  // the test on shared variables is atomic; the call follows on its outcome
                const auto ok = local(f.name + "_ok" + std::to_string(++k));
                body.push_back(atomic({ite(*guard, {assign(ok, number(Q(mdf::BigInt(1))))}, {assign(ok, number(Q()))})}));
                body.push_back(ite(compare(var(ok), "==", number(Q(mdf::BigInt(1)))), {invoke}));
            }
        }
        // the return: updates of the location, the result
        std::vector<Cond> rconds;
        for (const auto& a : r.attached)
            if (a.on_return && a.function == e) rconds.push_back(de_old(a.cond));
        std::vector<Statement> updates, snapshots;
        std::optional<Expr> result;
        if (!rconds.empty()) {
            std::vector<Polyhedron> pieces{Polyhedron::top()};
            for (const auto& cd : rconds) {
                auto p = poly::pieces(cd);
                if (!p) continue;
                std::vector<Polyhedron> next;
                for (const auto& x : pieces)
                    for (const auto& y : *p) {
                        auto m = x.meet(y);
                        if (!m.empty()) next.push_back(m);
                    }
                pieces = std::move(next);
            }
            if (pieces.empty()) {
                ActionSpec a;
                a.kind = ActionSpec::Kind::ret;
                a.text = e;
                out.failures.push_back(Failure{Failure::Kind::unsatisfiable, ref, a, conj(rconds), std::nullopt});
            } else {
                const Polyhedron P = pieces[0];
                for (const auto& v : P.vars()) {
                    const auto ox = old_of(v);
                    ghost(v, ox && writes[e].contains(*ox));
                }
                // the updates: each equality writes one variable of the location -- one whose old value it
                // keeps (its frame), else one no other function writes; one another function writes is read
                std::map<std::string, Linear> eqs;
                auto rank = [&](const std::string& x) {
                    if (writes[e].contains(x)) return 0;
                    for (const auto& [h, w] : writes)
                        if (h != e && w.contains(x)) return 2;
                    return 1;
                };
                for (const auto& eq : equalities(P)) {
                    std::optional<std::string> best;
                    for (const auto& x : shared)
                        if (eq.coef.contains(x) && !eqs.contains(x) && rank(x) < 2 && (!best || rank(x) < rank(*best))) best = x;
                    if (!best) continue;
                    const Linear rhs = solve(eq, *best);
                    bool ok = true;
                    for (const auto& v : vars_of(rhs)) ok = ok && rename.contains(v);
                    if (ok) eqs.emplace(*best, rhs);
                }
                std::set<std::string> done;
                while (done.size() < eqs.size()) {
                    bool progress = false;
                    for (const auto& [x, rhs] : eqs) {
                        if (done.contains(x)) continue;
                        bool ready = true;
                        for (const auto& v : vars_of(rhs)) ready = ready && (v == x || !eqs.contains(v) || done.contains(v));
                        if (!ready) continue;
                        Expr ex = *expression(rhs, rename);
                        // clamped into the variable's invariant: the interval analysis proves it
                        if (loc)
                            for (const auto& lv : loc->variables)
                                if (loc->name + "." + lv.name == x && lv.range) {
                                    if (lv.range->hi().finite()) ex = apply("min", {ex, number(lv.range->hi().value)});
                                    if (lv.range->lo().finite()) ex = apply("max", {ex, number(lv.range->lo().value)});
                                }
                        updates.push_back(assign(rename.at(x), ex));
                        Decision d;
                        d.kind = Decision::Kind::update;
                        d.in = ref;
                        d.target = qualified(x);
                        d.expr = ex;
                        d.from = P;
                        out.decisions.push_back(d);
                        done.insert(x);
                        progress = true;
                    }
                    if (!progress) {
                        out.failures.push_back(Failure{Failure::Kind::cycle, ref, std::nullopt, conj(rconds), std::nullopt});
                        break;
                    }
                }
                // the snapshots: the location's variables the return conditions read, as the effect left them
                for (const auto& v : P.vars())
                    if (shared.contains(v)) {
                        const auto n = local(f.name + "_new_" + sanitize(v));
                        snapshots.push_back(assign(n, var(rename.at(v))));
                    }
                // the result
                const std::string res = e + ".result";
                for (const auto& eq : equalities(P))
                    if (eq.coef.contains(res) && !result) result = expression(solve(eq, res), rename);
            }
        }
        if (f.result_type && !result) {
            if (last_result) result = var(*last_result);
            else result = number(Q());
        }
        if (f.result_type) {
            Decision d;
            d.kind = Decision::Kind::result;
            d.in = ref;
            d.expr = *result;
            out.decisions.push_back(d);
        }
        // the body: ghosts; calls; updates and result (atomic, on the shared variables)
        f.body.clear();
        if (!ghosts.empty()) f.body.push_back(atomic(ghosts));
        f.body.insert(f.body.end(), body.begin(), body.end());
        // the effect: late ghosts, updates, snapshots and the result, one atomic step
        std::vector<Statement> fin = late;
        fin.insert(fin.end(), updates.begin(), updates.end());
        fin.insert(fin.end(), snapshots.begin(), snapshots.end());
        if (f.result_type) {
            const auto rl = local(f.name + "_result", *f.result_type);
            fin.push_back(assign(rl, *result));
            if (!updates.empty() || !late.empty() || !snapshots.empty()) f.body.push_back(atomic(fin));
            else f.body.insert(f.body.end(), fin.begin(), fin.end());
            f.body.push_back(ret(var(rl)));
        } else if (!fin.empty()) {
            f.body.push_back(atomic(fin));
        }
        if (f.body.empty()) {
            Statement sk;
            f.body.push_back(sk);
        }
        f.has_body = true;
        out.generated.push_back(ref);
    }
    scope_conditions(s);
    infer_ontologies(s);  // (the services created: their ontologies, from the fields their rules use)
    return out;
}

/// The conditions on [call S.g] and [return S.g] are about one function's view of the data -- the
/// scope: on a return, g's own; on a call, its caller's (when one function calls S.g).  In a scope S.f:
///   old(X)       X when S.f was called: the ghost S.f keeps, written old(X, S.f);
///   T.h.result   the result of S.f's own call of T.h: the local S.f keeps it in;
///   X (return)   X as S.f left it: the snapshot taken in its atomic effect, written new(X, S.f).
/// So the verification reads what the function saw and did, not what a concurrent step did since.
void scope_conditions(Specification& s) {
    auto local_of = [&](const std::string& sv, const std::string& n) {
        for (const auto& v : s.services)
            if (v.name == sv)
                for (const auto& [m, t] : v.locals)
                    if (m == n) return true;
        return false;
    };
    auto body_of = [&](const std::string& sv, const std::string& fn) -> const std::vector<Statement>* {
        for (const auto& v : s.services)
            if (v.name == sv)
                for (const auto& f : v.functions)
                    if (f.name == fn) return &f.body;
        return nullptr;
    };
    auto calls_in = [](const std::vector<Statement>& b, const std::string& callee) {
        std::vector<const Statement*> out;
        std::function<void(const std::vector<Statement>&)> look = [&](const std::vector<Statement>& x) {
            for (const auto& st : x) {
                if (st.invocation && !st.invocation->probe && st.invocation->service + "." + st.invocation->function == callee) out.push_back(&st);
                look(st.body);
                look(st.otherwise);
            }
        };
        look(b);
        return out;
    };
    struct Scope {
        std::string sv, fn;
        bool on_return = false;
    };
    auto scope = [&](const ActionSpec& a) -> std::optional<Scope> {
        if (a.kind != ActionSpec::Kind::call && a.kind != ActionSpec::Kind::ret) return std::nullopt;
        const auto dot = a.text.find('.');
        if (dot == std::string::npos) return std::nullopt;
        if (a.kind == ActionSpec::Kind::ret) return Scope{a.text.substr(0, dot), a.text.substr(dot + 1), true};
        std::optional<Scope> out;
        for (const auto& v : s.services)
            for (const auto& f : v.functions)
                if (!calls_in(f.body, a.text).empty()) {
                    if (out) return std::nullopt;  // more than one caller: the plain reading
                    out = Scope{v.name, f.name, false};
                }
        return out;
    };
    auto scoped = [](const std::string& fn, const std::string& sv, const std::string& x, Expr e) {
        Expr w;
        w.kind = Expr::Kind::target;
        w.target = Target{sv, fn, {sv, fn}};
        Expr out;
        out.kind = Expr::Kind::apply;
        out.target = name_(x);
        out.kids = {std::move(e), w};
        return out;
    };
    std::function<void(Expr&, const Scope&)> ex = [&](Expr& e, const Scope& sc) {
        // already read in a scope (old(X, S.f), new(X, S.f)): as it is
        if (e.kind == Expr::Kind::apply && (e.target.name == "old" || e.target.name == "new") && e.kids.size() == 2) return;
        if (e.kind == Expr::Kind::apply && e.target.name == "old" && e.kids.size() == 1 && e.kids[0].kind == Expr::Kind::target) {
            if (local_of(sc.sv, sc.fn + "_old_" + sanitize(e.kids[0].target.to_string()))) e = scoped(sc.fn, sc.sv, "old", e.kids[0]);
            return;
        }
        if (e.kind == Expr::Kind::target && e.target.path.size() == 3 && e.target.path[2] == "result" &&
            !(e.target.path[0] == sc.sv && e.target.path[1] == sc.fn)) {
            if (const auto* b = body_of(sc.sv, sc.fn)) {
                const auto cs = calls_in(*b, e.target.path[0] + "." + e.target.path[1]);
                if (cs.size() == 1 && cs[0]->target) e.target = Target{sc.sv, cs[0]->target->name, {sc.sv, cs[0]->target->name}};
            }
            return;
        }
        if (sc.on_return && e.kind == Expr::Kind::target && e.target.path.size() == 2 &&
            local_of(sc.sv, sc.fn + "_new_" + sanitize(e.target.to_string()))) {
            e = scoped(sc.fn, sc.sv, "new", e);
            return;
        }
        for (auto& k : e.kids) ex(k, sc);
    };
    std::function<void(Cond&, const Scope&)> cd = [&](Cond& c, const Scope& sc) {
        for (auto& x : c.sides) ex(x, sc);
        for (auto& k : c.kids) cd(k, sc);
    };
    // the state formula right after the step: data, and its boolean combinations
    std::function<void(Hml&, const Scope&)> after = [&](Hml& h, const Scope& sc) {
        if (h.kind == Hml::Kind::data) cd(h.data, sc);
        if (h.kind == Hml::Kind::conjunction || h.kind == Hml::Kind::disjunction)
            for (auto& k : h.kids) after(k, sc);
    };
    std::function<void(Hml&)> walk = [&](Hml& h) {
        if ((h.kind == Hml::Kind::box || h.kind == Hml::Kind::diamond) && !h.any && !h.complement && h.actions.size() == 1)
            if (const auto sc = scope(h.actions[0]))
                for (auto& k : h.kids) after(k, *sc);
        for (auto& a : h.args)
            if (a.where)
                if (const auto sc = scope(a.action)) cd(*a.where, *sc);
        for (auto& k : h.kids) walk(k);
    };
    for (auto& p : s.properties)
        if (!p.deadlockfree) walk(p.formula);
    for (auto& e : s.equations) walk(e.body);
}


}  // namespace spec::gen
