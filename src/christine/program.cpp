// formallogic -- Christine: a proof as a program (Curry-Howard), in the While syntax of the
// orchestration language, for the IDE's prover (the nCic browser, the proof being built).
// Nothing is erased: a proof of ∀n, P n is a function of n; an induction on a Peano number is the
// loop of its primitive recursion (the hypothesis the accumulator); any other elimination is a
// match, its induction hypotheses recursive calls; a rewriting (eq_ind) a transport; an open goal
// of a proof being built is a hole, shown as …
// GNU GPL v3 or later (see COPYING).
#include <regex>
#include <sstream>

#include "christine/christine.hpp"

namespace christine {

namespace {

std::string short_name(const std::string& n) {
    const auto d = n.rfind('.');
    return d == std::string::npos ? n : n.substr(d + 1);
}

/// a type, readable: the inductives by their names
std::string type_text(const T& t) {
    static const std::regex ind(R"(\(inductive ([A-Za-z_][\w.']*)[^()]*(\([^()]*\)[^()]*)*\))");
    std::string s = to_string(t);
    std::string out;
    for (int round = 0; round < 3; ++round) {
        out = std::regex_replace(s, ind, "$1");
        if (out == s) break;
        s = out;
    }
    // Coq.nat -> nat, Coq.nat.Succ -> Succ
    static const std::regex qual(R"(\bCoq\.(?:[a-z_]+\.)?([A-Za-z_]\w*))");
    return std::regex_replace(s, qual, "$1");
}

bool hole(const T& t) { return t && t->k == Node::K::Var && !t->name.empty() && t->name[0] == '?'; }

/// an argument of the type eliminated (its head, up to qualification: list A for list); not a nested
/// occurrence (list tree is no recursive argument of tree)
bool recursive_arg(const IndP& ind, T d) {
    while (d && d->k == Node::K::App) d = d->a;
    if (!d) return false;
    if (d->k == Node::K::Var) return names_match(d->name, ind->name);
    if (d->k == Node::K::Inductive) return d->ind && d->ind->name == ind->name;
    return false;
}

/// the arguments of a constructor, after the inductive's parameters: whether each is recursive
std::vector<bool> ctor_args(const IndP& ind, const Constructor& c) {
    std::vector<bool> out;
    std::size_t skip = ind->params.size();
    for (T ty = c.type; ty && ty->k == Node::K::Pi; ty = ty->b) {
        if (skip > 0) {
            --skip;
            continue;
        }
        out.push_back(recursive_arg(ind, ty->a));
    }
    return out;
}

/// a Peano type: a nullary constructor and one with a single, recursive, argument
bool peano(const IndP& ind) {
    if (!ind || ind->constrs.size() != 2) return false;
    int zero = 0, succ = 0;
    for (const auto& c : ind->constrs) {
        const auto a = ctor_args(ind, c);
        if (a.empty()) ++zero;
        if (a.size() == 1 && a[0]) ++succ;
    }
    return zero == 1 && succ == 1;
}

/// a term, peeled of its leading λs (up to n of them): their names, and the body
std::pair<std::vector<std::string>, T> peel(T t, std::size_t n) {
    std::vector<std::string> names;
    while (t && t->k == Node::K::Lam && names.size() < n) {
        names.push_back(t->name);
        t = t->b;
    }
    return {names, t};
}

struct Writer {
    std::string fn;          // the function being written (its recursive calls)
    std::vector<std::string> params;  // its parameters (a recursive call passes them, the one recurred on replaced)
    std::ostringstream o;
    int fresh = 0;

    std::string expr(const T& t) {
        if (!t) return "…";
        if (hole(t)) return "…";
        switch (t->k) {
            case Node::K::Var: return short_name(t->name);
            case Node::K::Number: return std::to_string(t->value);
            case Node::K::String: return "\"" + t->str + "\"";
            case Node::K::Universe:
            case Node::K::Pi:
            case Node::K::Inductive: return type_text(t);
            case Node::K::Constr: {
                std::string name = "C" + std::to_string(t->index);
                for (const auto& c : t->ind->constrs)
                    if (c.index == t->index) name = c.name;
                if (t->args.empty()) return name;
                std::string as;
                for (const auto& a : t->args) as += (as.empty() ? "" : ", ") + expr(a);
                return name + "(" + as + ")";
            }
            case Node::K::App: {
                const auto [head, args] = collect_app_args(t);
                std::string as;
                for (const auto& a : args) as += (as.empty() ? "" : ", ") + expr(a);
                const bool simple = head && (head->k == Node::K::Var || head->k == Node::K::Constr || head->k == Node::K::Inductive);
                const std::string h = simple ? expr(head) : "(" + expr(head) + ")";
                return h + "(" + as + ")";
            }
            case Node::K::Lam: {
                auto [names, body] = peel(t, 64);
                std::string ps;
                for (const auto& n : names) ps += (ps.empty() ? "" : ", ") + n;
                return "fun (" + ps + ") => " + expr(body);
            }
            case Node::K::Let: {
                std::string ds;
                for (const auto& [n, e] : t->decls) ds += n + " = " + expr(e) + "; ";
                return "let " + ds + "in " + expr(t->b);
            }
            case Node::K::Ind: {
                std::string cs;
                for (std::size_t i = 0; i < t->args.size(); ++i) cs += (cs.empty() ? "" : " | ") + expr(t->args[i]);
                return "elim " + expr(t->b) + " { " + cs + " }";
            }
            case Node::K::Fixpoint: {
                // a recursive function of the module, applied: its call
                if (t->args.empty()) return short_name(t->name);
                std::string as;
                for (const auto& a : t->args) as += (as.empty() ? "" : ", ") + expr(a);
                return short_name(t->name) + "(" + as + ")";
            }
            default: return type_text(t);
        }
    }

    /// the motive λx. P x, written P(x) := …
    std::string motive(const T& m) {
        if (!m || m->k != Node::K::Lam) return "";
        return ": P(" + m->name + ") := " + type_text(m->b);
    }

    void line(int depth, const std::string& s) { o << std::string(2 * static_cast<std::size_t>(depth), ' ') << s << "\n"; }

    bool uses_codes = false;  // a general inductive matched: the helpers Code.fst, Code.snd

    static bool has_hole(const T& t) {
        if (!t) return false;
        if (hole(t)) return true;
        if (has_hole(t->a) || has_hole(t->b)) return true;
        for (const auto& x : t->args)
            if (has_hole(x)) return true;
        for (const auto& [n, e] : t->decls)
            if (has_hole(e)) return true;
        return false;
    }
    static std::string shorten(std::string s, std::size_t n = 110) {
        if (s.size() > n) s = s.substr(0, n) + " ...";
        return s;
    }

    /// the statements computing (the witness of) t into `into` -- or returning it.  A proof is the
    /// value 1, as a theorem compiled into a service returns 1: its proof term is the comment; a
    /// hypothesis is its variable; a part not proved yet is …
    void stmts(const T& t, int depth, const std::string& into) {
        auto assign = [&](const std::string& e, const std::string& why = "") {
            const std::string c = why.empty() ? "" : "   // " + why;
            line(depth, (into.empty() ? "return " + e : into + " := " + e) + ";" + c);
        };
        if (t && t->k == Node::K::Let) {
            for (const auto& [n, e] : t->decls) stmts(e, depth, n);
            stmts(t->b, depth, into);
            return;
        }
        if (!t || t->k != Node::K::Ind || !t->ind) {
            if (!t || hole(t)) assign("…", "to prove");
            else if (t->k == Node::K::Var) assign(short_name(t->name));
            else assign(has_hole(t) ? "…" : "1", shorten(expr(t)));
            return;
        }
        const IndP ind = t->ind;
        const std::string x = expr(t->b);
        if (peano(ind) && t->args.size() == 2) {
            // the primitive recursion of an induction on a Peano number (a numeral): a loop, the
            // hypothesis its accumulator -- from the base case up to x
            int zero = 0;
            for (std::size_t i = 0; i < ind->constrs.size(); ++i)
                if (!ctor_args(ind, ind->constrs[i]).empty()) zero = 1 - static_cast<int>(i);
            const std::string ih = "ih" + std::to_string(++fresh), k = "k" + std::to_string(fresh);
            line(depth, "// by induction on " + x + motive(t->a));
            stmts(t->args[static_cast<std::size_t>(zero)], depth, ih);
            line(depth, k + " := 0;");
            line(depth, "while (" + k + " < " + x + ") {   // P(" + k + ") -> P(" + k + " + 1)");
            const auto [names, body] = peel(t->args[static_cast<std::size_t>(1 - zero)], 2);
            Writer inner{fn, params, {}, fresh};
            inner.stmts(body, depth + 1, ih);
            fresh = inner.fresh;
            uses_codes = uses_codes || inner.uses_codes;
            std::string b = inner.o.str();
            if (names.size() >= 1) b = std::regex_replace(b, std::regex("\\b" + names[0] + "\\b"), k);
            if (names.size() >= 2) b = std::regex_replace(b, std::regex("\\b" + names[1] + "\\b"), ih);
            o << b;
            line(depth + 1, k + " := " + k + " + 1;");
            line(depth, "}");
            if (into.empty()) line(depth, "return " + ih + ";");
            else if (into != ih) line(depth, into + " := " + ih + ";");
            return;
        }
        // any other elimination: on the value's code -- a Peano number its numeral, an enumeration its
        // constructor's index, any other ⟨c, ⟨a1, ⟨…, ak⟩⟩⟩ (the compiled Christine code's) --, the
        // induction hypotheses the recursive calls on the recursive arguments
        bool rec = false, nullary = true;
        for (const auto& c : ind->constrs)
            for (bool r : ctor_args(ind, c)) {
                rec = rec || r;
                nullary = false;
            }
        line(depth, std::string(rec ? "// by structural induction on " : "// by cases on ") + x + " (" + short_name(ind->name) + ")" + motive(t->a));
        const std::string c = "c" + std::to_string(++fresh), r = "r" + std::to_string(fresh);
        const bool peano_like = peano(ind);
        if (!nullary && !peano_like) {
            uses_codes = true;
            line(depth, c + " := Code.fst(" + x + ");");
            line(depth, r + " := Code.snd(" + x + ");");
        }
        for (std::size_t i = 0; i < ind->constrs.size() && i < t->args.size(); ++i) {
            const Constructor& con = ind->constrs[i];
            const std::vector<bool> args = ctor_args(ind, con);
            std::size_t binders = args.size();
            for (bool a : args) binders += a ? 1 : 0;
            const auto [names, body] = peel(t->args[i], binders);
            const std::string test = nullary || peano_like ? x + " == " + std::to_string(peano_like ? (args.empty() ? 0 : 1) : static_cast<int>(i))
                                                         : c + " == " + std::to_string(i);
            const std::string cond = peano_like && !args.empty() ? x + " > 0" : test;
            line(depth, std::string(i == 0 ? "if" : "} else if") + " (" + cond + ") {   // " + con.name);
            // its arguments (as named in the proof), then its hypotheses
            std::vector<std::string> hyps;
            std::size_t at = 0;
            std::string rest = r;
            for (std::size_t a = 0; a < args.size(); ++a) {
                const std::string n = at < names.size() ? names[at] : "_";
                ++at;
                if (peano_like) line(depth + 1, n + " := " + x + " - 1;");
                else if (a + 1 == args.size()) line(depth + 1, n + " := " + rest + ";");
                else {
                    line(depth + 1, n + " := Code.fst(" + rest + ");");
                    const std::string next = r + "_" + std::to_string(a + 1);
                    line(depth + 1, next + " := Code.snd(" + rest + ");");
                    rest = next;
                }
                if (args[a]) {
                    const std::string h = at < names.size() ? names[at] : "_";
                    ++at;
                    std::string call;
                    bool replaced = false;
                    for (const auto& p : params) {
                        const bool here = p == x;
                        replaced = replaced || here;
                        call += (call.empty() ? "" : ", ") + (here ? n : p);
                    }
                    if (!replaced) call = n;
                    hyps.push_back(h + " := " + (fn.empty() ? "recurse" : fn) + "(" + call + ");");
                }
            }
            for (const auto& h : hyps) line(depth + 1, h + "   // the induction hypothesis");
            stmts(body, depth + 1, into);
        }
        line(depth, "}");
    }
};

/// the codes' projections, in While: ⟨x, y⟩ = 2^K + 2·2^K·(L + 2^K·(x + 2^L·y)), L the bit length of
/// x, K that of L (spec::chr::pair)
const char* code_helpers() {
    return "// the codes of the compiled Christine code: <x, y> = 2^K + 2*2^K*(L + 2^K*(x + 2^L*y)),\n"
           "// L the bit length of x, K that of L\n"
           "private function Code.fst(v : INTEGER) -> INTEGER\n{\n"
           "  k := 1;\n  while (mod(idiv(v, k), 2) == 0) { k := k * 2; }\n"
           "  w := idiv(v, 2 * k);\n  l := mod(w, k);\n  return mod(idiv(w, k), pow(2, l));\n}\n"
           "private function Code.snd(v : INTEGER) -> INTEGER\n{\n"
           "  k := 1;\n  while (mod(idiv(v, k), 2) == 0) { k := k * 2; }\n"
           "  w := idiv(v, 2 * k);\n  l := mod(w, k);\n  return idiv(idiv(w, k), pow(2, l));\n}\n";
}

}  // namespace

std::string pretty(const T& t) { return type_text(t); }

std::string while_of_proof(const std::string& name, const T& type, const T& term) {
    Writer w;
    w.fn = name;
    // the parameters: the statement's ∀ (Π), named as the proof's λs name them
    std::vector<std::pair<std::string, std::string>> params;
    T ty = type, body = term;
    while (ty && ty->k == Node::K::Pi) {
        std::string n = ty->name;
        if (body && body->k == Node::K::Lam) {
            n = body->name;
            body = body->b;
        } else {
            body = body ? app(body, var(n)) : body;
        }
        params.emplace_back(n, type_text(ty->a));
        ty = ty->b;
    }
    std::string ps, what;
    for (const auto& [n, t] : params) {
        ps += (ps.empty() ? "" : ", ") + n + " : INTEGER";
        what += (what.empty() ? "" : ", ") + n + " : " + t;
        w.params.push_back(n);
    }
    std::ostringstream head;
    head << "// " << name << " : forall " << (what.empty() ? "" : "(" + what + "), ") << type_text(ty) << "\n";
    head << "// its proof, as a program (Curry-Howard): a proof is the value 1 (a theorem compiled into a\n"
         << "// service returns 1), each step's proof term a comment; the values are their codes\n";
    head << "private function " << name << "(" << ps << ") -> INTEGER\n{\n";
    w.stmts(body, 1, "");
    std::string out = head.str() + w.o.str() + "}\n";
    if (w.uses_codes) out += code_helpers();
    return out;
}

}  // namespace christine
