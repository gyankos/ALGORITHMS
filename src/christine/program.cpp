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

/// a Peano type: a nullary constructor and one with a single, recursive, argument
bool peano(const IndP& ind) {
    if (!ind || ind->constrs.size() != 2) return false;
    int zero = 0, succ = 0;
    for (const auto& c : ind->constrs) {
        int n = 0;
        bool rec = false;
        for (T ty = c.type; ty && ty->k == Node::K::Pi; ty = ty->b) {
            ++n;
            const std::string d = to_string(ty->a);
            rec = rec || d.find(ind->name) != std::string::npos || d == short_name(ind->name);
        }
        if (n == 0) ++zero;
        if (n == 1 && rec) ++succ;
    }
    return zero == 1 && succ == 1;
}

/// the arguments of a constructor (their names, whether recursive)
std::vector<bool> ctor_args(const IndP& ind, const Constructor& c) {
    std::vector<bool> out;
    for (T ty = c.type; ty && ty->k == Node::K::Pi; ty = ty->b) {
        const std::string d = to_string(ty->a);
        out.push_back(d.find(ind->name) != std::string::npos || d == short_name(ind->name));
    }
    return out;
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
            case Node::K::Fixpoint: return "fix " + t->name;
            default: return type_text(t);
        }
    }

    /// the motive λx. P x, written P(x) := …
    std::string motive(const T& m) {
        if (!m || m->k != Node::K::Lam) return "";
        return ": P(" + m->name + ") := " + type_text(m->b);
    }

    void line(int depth, const std::string& s) { o << std::string(2 * static_cast<std::size_t>(depth), ' ') << s << "\n"; }

    /// the statements computing t into `into` (or returning it)
    void stmts(const T& t, int depth, const std::string& into) {
        auto assign = [&](const std::string& e) { line(depth, into.empty() ? "return " + e + ";" : into + " := " + e + ";"); };
        if (t && t->k == Node::K::Let) {
            for (const auto& [n, e] : t->decls) stmts(e, depth, n);
            stmts(t->b, depth, into);
            return;
        }
        if (!t || t->k != Node::K::Ind || !t->ind) {
            assign(expr(t));
            return;
        }
        const IndP ind = t->ind;
        const std::string x = expr(t->b);
        if (peano(ind) && t->args.size() == 2) {
            // the primitive recursion of an induction on a Peano number: a loop, the hypothesis
            // its accumulator -- from the base case up to x
            int zero = 0;
            for (std::size_t i = 0; i < ind->constrs.size(); ++i)
                if (!ctor_args(ind, ind->constrs[i]).empty()) zero = 1 - static_cast<int>(i);
            const std::string ih = "ih" + std::to_string(++fresh), k = "k" + std::to_string(fresh);
            line(depth, "// by induction on " + x + motive(t->a));
            stmts(t->args[static_cast<std::size_t>(zero)], depth, ih);
            line(depth, k + " := 0;");
            line(depth, "while (" + k + " < " + x + ") {   // from the case " + k + " to the case " + k + " + 1");
            const auto [names, body] = peel(t->args[static_cast<std::size_t>(1 - zero)], 2);
            // the step's own names: the predecessor and the hypothesis
            Writer inner{fn, {}, fresh};
            std::string b;
            {
                inner.stmts(body, depth + 1, ih);
                b = inner.o.str();
                fresh = inner.fresh;
            }
            if (names.size() >= 1) b = std::regex_replace(b, std::regex("\\b" + names[0] + "\\b"), k);
            if (names.size() >= 2) b = std::regex_replace(b, std::regex("\\b" + names[1] + "\\b"), ih);
            o << b;
            line(depth + 1, k + " := " + k + " + 1;");
            line(depth, "}");
            assign(ih);
            return;
        }
        // any other elimination: a match on the constructor, the hypotheses recursive calls
        line(depth, "// by cases on " + x + " (" + short_name(ind->name) + ")" + motive(t->a));
        for (std::size_t i = 0; i < ind->constrs.size() && i < t->args.size(); ++i) {
            const Constructor& c = ind->constrs[i];
            const std::vector<bool> rec = ctor_args(ind, c);
            std::size_t binders = rec.size();
            for (bool r : rec) binders += r ? 1 : 0;
            const auto [names, body] = peel(t->args[i], binders);
            std::string pat, hyps;
            std::size_t at = 0;
            for (bool r : rec) {
                const std::string a = at < names.size() ? names[at] : "_";
                ++at;
                pat += (pat.empty() ? "" : ", ") + a;
                if (r) {
                    const std::string h = at < names.size() ? names[at] : "_";
                    ++at;
                    hyps += h + " := " + (fn.empty() ? "recurse" : fn) + "(" + a + "); ";
                }
            }
            line(depth, std::string(i == 0 ? "if" : "} else if") + " (" + x + " is " + c.name + (pat.empty() ? "" : "(" + pat + ")") + ") {");
            if (!hyps.empty()) line(depth + 1, hyps.substr(0, hyps.size() - 1) + "   // the induction hypotheses");
            stmts(body, depth + 1, into);
        }
        line(depth, "}");
    }
};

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
    std::string ps;
    for (const auto& [n, t] : params) ps += (ps.empty() ? "" : ", ") + n + " : " + t;
    w.o << "// " << name << ", the program of its proof (Curry-Howard)\n";
    w.o << "function " << name << "(" << ps << ") -> " << type_text(ty) << "\n{\n";
    w.stmts(body, 1, "");
    w.o << "}\n";
    return w.o.str();
}

}  // namespace christine
