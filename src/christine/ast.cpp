// formallogic -- Christine: terms, equality, printing (lib/christine/ast.ex).
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <cctype>

#include "christine/christine.hpp"

namespace christine {

namespace {
std::shared_ptr<Node> mk(Node::K k) {
    auto n = std::make_shared<Node>();
    n->k = k;
    return n;
}
}  // namespace

T var(const std::string& n) {
    auto x = mk(Node::K::Var);
    x->name = n;
    return x;
}
T universe(long long level) {
    auto x = mk(Node::K::Universe);
    x->value = level;
    return x;
}
T pi(const std::string& n, T a, T b) {
    auto x = mk(Node::K::Pi);
    x->name = n;
    x->a = std::move(a);
    x->b = std::move(b);
    return x;
}
T arrow(T a, T b) { return pi("_", std::move(a), std::move(b)); }
T lam(const std::string& n, T a, T b) {
    auto x = mk(Node::K::Lam);
    x->name = n;
    x->a = std::move(a);
    x->b = std::move(b);
    return x;
}
T app(T f, T a) {
    auto x = mk(Node::K::App);
    x->a = std::move(f);
    x->b = std::move(a);
    return x;
}
T inductive(IndP i) {
    auto x = mk(Node::K::Inductive);
    x->ind = std::move(i);
    return x;
}
T constr(int index, IndP ind, std::vector<T> args) {
    auto x = mk(Node::K::Constr);
    x->index = index;
    x->ind = std::move(ind);
    x->args = std::move(args);
    return x;
}
T ind_elim(IndP ind, T motive, std::vector<T> cases, T term, std::optional<std::string> fix_name, std::vector<T> fix_args,
           bool has_fix_args) {
    auto x = mk(Node::K::Ind);
    x->ind = std::move(ind);
    x->a = std::move(motive);
    x->args = std::move(cases);
    x->b = std::move(term);
    x->fix_name = std::move(fix_name);
    x->fix_args = std::move(fix_args);
    x->has_fix_args = has_fix_args;
    return x;
}
T fixpoint(const std::string& name, T domain, T body, std::vector<T> args) {
    auto x = mk(Node::K::Fixpoint);
    x->name = name;
    x->a = std::move(domain);
    x->b = std::move(body);
    x->args = std::move(args);
    return x;
}
T let(std::vector<std::pair<std::string, T>> decls, T body) {
    auto x = mk(Node::K::Let);
    x->decls = std::move(decls);
    x->b = std::move(body);
    return x;
}
T number(long long v) {
    auto x = mk(Node::K::Number);
    x->value = v;
    return x;
}
T string_lit(const std::string& s) {
    auto x = mk(Node::K::String);
    x->str = s;
    return x;
}
T lambda(std::vector<std::pair<std::string, T>> binders, T body) {
    auto x = mk(Node::K::Lambda);
    x->decls = std::move(binders);
    x->b = std::move(body);
    return x;
}
T case_(T expr, std::vector<std::pair<T, T>> branches) {
    auto x = mk(Node::K::Case);
    x->a = std::move(expr);
    x->branches = std::move(branches);
    return x;
}
T binder_cons(const std::string& name, std::vector<T> args) {
    auto x = mk(Node::K::BinderCons);
    x->name = name;
    x->args = std::move(args);
    return x;
}
T error(const std::string& tag, T payload, const std::string& printed) {
    auto x = mk(Node::K::Error);
    x->name = tag;
    x->a = std::move(payload);
    x->str = printed;
    return x;
}

bool is(const T& t, Node::K k) { return t && t->k == k; }
bool is_var(const T& t, const std::string& name) { return t && t->k == Node::K::Var && t->name == name; }

// ---------------------------------------------------------------- equality (Elixir ==), order

bool deep_equal(const IndP& x, const IndP& y) {
    if (x == y) return true;
    if (!x || !y) return false;
    if (x->name != y->name || x->level != y->level || x->params_nil != y->params_nil || x->constrs_nil != y->constrs_nil) return false;
    if (x->params.size() != y->params.size() || x->constrs.size() != y->constrs.size()) return false;
    for (std::size_t i = 0; i < x->params.size(); ++i)
        if (x->params[i].first != y->params[i].first || !deep_equal(x->params[i].second, y->params[i].second)) return false;
    for (std::size_t i = 0; i < x->constrs.size(); ++i)
        if (x->constrs[i].index != y->constrs[i].index || x->constrs[i].name != y->constrs[i].name ||
            !deep_equal(x->constrs[i].type, y->constrs[i].type))
            return false;
    return true;
}

bool deep_equal(const T& x, const T& y) {
    if (x == y) return true;
    if (!x || !y) return false;
    if (x->k != y->k || x->name != y->name || x->value != y->value || x->index != y->index || x->str != y->str) return false;
    if (!deep_equal(x->a, y->a) || !deep_equal(x->b, y->b) || !deep_equal(x->ind, y->ind)) return false;
    if (x->args.size() != y->args.size() || x->fix_args.size() != y->fix_args.size() || x->decls.size() != y->decls.size() ||
        x->branches.size() != y->branches.size() || x->fix_name != y->fix_name || x->has_fix_args != y->has_fix_args)
        return false;
    for (std::size_t i = 0; i < x->args.size(); ++i)
        if (!deep_equal(x->args[i], y->args[i])) return false;
    for (std::size_t i = 0; i < x->fix_args.size(); ++i)
        if (!deep_equal(x->fix_args[i], y->fix_args[i])) return false;
    for (std::size_t i = 0; i < x->decls.size(); ++i)
        if (x->decls[i].first != y->decls[i].first || !deep_equal(x->decls[i].second, y->decls[i].second)) return false;
    for (std::size_t i = 0; i < x->branches.size(); ++i)
        if (!deep_equal(x->branches[i].first, y->branches[i].first) || !deep_equal(x->branches[i].second, y->branches[i].second))
            return false;
    return true;
}

int compare(const T& x, const T& y) {
    if (x == y) return 0;
    if (!x) return -1;
    if (!y) return 1;
    if (x->k != y->k) return x->k < y->k ? -1 : 1;
    if (int c = x->name.compare(y->name)) return c < 0 ? -1 : 1;
    if (x->value != y->value) return x->value < y->value ? -1 : 1;
    if (x->index != y->index) return x->index < y->index ? -1 : 1;
    if (int c = x->str.compare(y->str)) return c < 0 ? -1 : 1;
    if (int c = compare(x->a, y->a)) return c;
    if (int c = compare(x->b, y->b)) return c;
    const std::string ix = x->ind ? x->ind->name : "", iy = y->ind ? y->ind->name : "";
    if (int c = ix.compare(iy)) return c < 0 ? -1 : 1;
    if (x->args.size() != y->args.size()) return x->args.size() < y->args.size() ? -1 : 1;
    for (std::size_t i = 0; i < x->args.size(); ++i)
        if (int c = compare(x->args[i], y->args[i])) return c;
    return 0;
}

// ---------------------------------------------------------------- printing

namespace {
bool complex(const T& t) {
    if (!t) return false;
    switch (t->k) {
        case Node::K::App:
        case Node::K::Lam:
        case Node::K::Pi:
        case Node::K::Let:
        case Node::K::Ind: return true;
        case Node::K::Constr: return !t->args.empty();
        default: return false;
    }
}
bool binds_tightly(const T& t) {
    if (!t) return false;
    switch (t->k) {
        case Node::K::Var:
        case Node::K::App: return true;
        case Node::K::Constr: return t->args.empty();
        case Node::K::Inductive: return t->ind->params.empty();
        default: return false;
    }
}
std::string inspect_string(const std::string& s) {
    std::string o = "\"";
    for (char c : s) {
        if (c == '"' || c == '\\') o += '\\';
        if (c == '\n') {
            o += "\\n";
            continue;
        }
        o += c;
    }
    return o + "\"";
}
}  // namespace

std::string to_string(const Inductive& i) {
    std::string ps;
    for (const auto& [n, ty] : i.params) ps += (ps.empty() ? "" : " ") + ("(" + n + " : " + to_string(ty) + ")");
    return "(inductive " + i.name + " " + ps + ")";
}

std::string to_string(const T& t) {
    if (!t) return "nil";
    switch (t->k) {
        case Node::K::Var: return t->name;
        case Node::K::Universe: return "U" + std::to_string(t->value);
        case Node::K::Pi: {
            const std::string d = complex(t->a) ? "(" + to_string(t->a) + ")" : to_string(t->a);
            return "(" + t->name + " : " + d + ") -> " + to_string(t->b);
        }
        case Node::K::Lam: return "(λ " + t->name + " : " + to_string(t->a) + " -> " + to_string(t->b) + ")";
        case Node::K::App: {
            const std::string f = binds_tightly(t->a) ? to_string(t->a) : "(" + to_string(t->a) + ")";
            const std::string a = complex(t->b) ? "(" + to_string(t->b) + ")" : to_string(t->b);
            return f + " " + a;
        }
        case Node::K::Inductive: return to_string(*t->ind);
        case Node::K::Fixpoint: {
            if (t->args.empty()) return "(fix " + t->name + " := " + to_string(t->b) + ")";
            std::string as;
            for (const auto& x : t->args) as += (as.empty() ? "" : " ") + to_string(x);
            return "(fix " + t->name + " " + as + ")";
        }
        case Node::K::Ind: {
            std::string cs;
            for (const auto& c : t->args) cs += (cs.empty() ? "" : " | ") + to_string(c);
            return "match " + to_string(t->b) + " in " + to_string(t->a) + " with " + cs;
        }
        case Node::K::Constr: {
            std::string name = "Constr" + std::to_string(t->index) + "(" + t->ind->name + ")";
            for (const auto& c : t->ind->constrs)
                if (c.index == t->index) {
                    name = t->ind->name + "." + c.name;
                    break;
                }
            if (t->args.empty()) return name;
            std::string as;
            for (const auto& x : t->args) as += (as.empty() ? "" : " ") + (complex(x) ? "(" + to_string(x) + ")" : to_string(x));
            return "(" + name + " " + as + ")";
        }
        case Node::K::Let: {
            std::string ds;
            for (const auto& [n, e] : t->decls) ds += (ds.empty() ? "" : "; ") + n + " = " + to_string(e);
            return "let " + ds + " in " + to_string(t->b);
        }
        case Node::K::Number: return std::to_string(t->value);
        case Node::K::String: return inspect_string(t->str);
        case Node::K::Lambda: {
            std::string ps;
            for (const auto& [n, ty] : t->decls) ps += (ps.empty() ? "" : " ") + (is_var(ty, "Any") ? n : "(" + n + " : " + to_string(ty) + ")");
            return "\\" + ps + " -> " + to_string(t->b);
        }
        case Node::K::Case: {
            std::string bs;
            for (const auto& [p, b] : t->branches) bs += (bs.empty() ? "" : " | ") + to_string(p) + " => " + to_string(b);
            return "match " + to_string(t->a) + " with " + bs;
        }
        case Node::K::BinderCons: {
            if (t->args.empty()) return t->name;
            std::string as;
            for (const auto& x : t->args) as += (as.empty() ? "" : " ") + (is(x, Node::K::Var) ? x->name : to_string(x));
            return t->name + " " + as;
        }
        case Node::K::Error: return t->str;
    }
    return "";
}

bool names_match(const std::string& a, const std::string& b) {
    std::string n1 = a, n2 = b;
    for (auto& c : n1) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    for (auto& c : n2) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    auto ends = [](const std::string& s, const std::string& suf) { return s.size() >= suf.size() && s.compare(s.size() - suf.size(), suf.size(), suf) == 0; };
    return n1 == n2 || ends(n1, "." + n2) || ends(n2, "." + n1);
}

}  // namespace christine
