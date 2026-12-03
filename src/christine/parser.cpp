// formallogic -- Christine: the parser (lib/christine/parser.ex), function by function.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>

#include "christine/christine.hpp"

namespace christine {

namespace {

using Toks = std::vector<Token>;

/// A parse result: ok with a value and the position after it, or an error.
template <class V>
struct R {
    bool ok = false;
    V v{};
    std::size_t at = 0;
    std::string err;
    static R good(V v, std::size_t at) { return R{true, std::move(v), at, {}}; }
    static R bad(std::string e) { return R{false, V{}, 0, std::move(e)}; }
};

struct P {
    const Toks& t;
    bool end(std::size_t i) const { return i >= t.size(); }
    const Token* at(std::size_t i) const { return i < t.size() ? &t[i] : nullptr; }
    bool kind(std::size_t i, const char* k) const { return i < t.size() && t[i].kind == k; }
    bool ident(std::size_t i) const { return kind(i, "ident"); }
    std::size_t skip(std::size_t i) const {
        while (i < t.size() && (t[i].kind == "v_left_brace" || t[i].kind == "v_semicolon" || t[i].kind == "v_right_brace" || t[i].kind == "semicolon"))
            ++i;
        return i;
    }
    std::size_t to_dot(std::size_t i) const {  // drop_while not dot
        while (i < t.size() && t[i].kind != "dot") ++i;
        return i;
    }
    /// {:ok, x, rest} after an optional dot
    std::size_t after_optional_dot(std::size_t i) const {
        const std::size_t j = skip(i);
        return kind(j, "dot") ? j + 1 : i;
    }

    // ---------------------------------------------------------------- module, declarations
    R<Module> module() {
        std::size_t i = skip(0);
        if (kind(i, "module")) {
            auto n = module_name(i + 1);
            if (!n.ok) return R<Module>::bad(n.err);
            const std::size_t j = skip(n.at);
            if (!kind(j, "dot")) return R<Module>::bad("expected_dot_after_module_name");
            auto ds = decls(j + 1);
            if (!ds.ok) return R<Module>::bad(ds.err);
            return R<Module>::good(Module{n.v, ds.v}, ds.at);
        }
        auto ds = decls(i);
        if (!ds.ok) return R<Module>::bad(ds.err);
        return R<Module>::good(Module{"Main", ds.v}, ds.at);
    }
    R<std::string> module_name(std::size_t i) {
        i = skip(i);
        if (!ident(i)) return R<std::string>::bad("invalid_module_name");
        std::string name = t[i].text;
        ++i;
        while (kind(i, "dot") && ident(i + 1)) {
            name += "." + t[i + 1].text;
            i += 2;
        }
        return R<std::string>::good(name, i);
    }
    R<std::vector<Decl>> decls(std::size_t i) {
        std::vector<Decl> acc;
        while (true) {
            const std::size_t j = skip(i);
            if (end(j)) return R<std::vector<Decl>>::good(acc, j);
            auto d = decl(j);
            if (!d.ok) return R<std::vector<Decl>>::bad(d.err);
            for (auto& x : d.v) acc.push_back(std::move(x));
            i = d.at;
        }
    }
    static Decl skipped(const std::string& what) {
        Decl d;
        d.k = Decl::K::Skipped;
        d.name = what;
        return d;
    }
    std::string tokens_to_string(std::size_t b, std::size_t e) const {
        std::string out;
        bool first = true;
        for (std::size_t k = b; k < e; ++k) {
            const Token& x = t[k];
            std::string s;
            if (x.kind == "ident" || x.kind == "operator") s = x.text;
            else if (x.kind == "number") s = std::to_string(x.number);
            else if (x.kind == "string") s = "\"" + x.text + "\"";
            else {
                static const std::map<std::string, std::string> m = {
                    {"dot", "."}, {"colon", ":"}, {"assign", ":="}, {"fat_arrow", "=>"}, {"arrow", "->"}, {"back_arrow", "<-"},
                    {"iff", "<->"}, {"cons", "::"}, {"left_paren", "("}, {"right_paren", ")"}, {"left_bracket", "["},
                    {"right_bracket", "]"}, {"left_brace", "{"}, {"right_brace", "}"}, {"comma", ","}, {"pipe", "|"},
                    {"plus", "+"}, {"minus", "-"}, {"star", "*"}, {"slash", "/"}, {"equal", "="}, {"tilde", "~"},
                    {"and_kw", "/\\"}, {"or_kw", "\\/"}, {"not_equal", "<>"}, {"semicolon", ";"}, {"forall", "forall"},
                    {"exists", "exists"}, {"fun_kw", "fun"}, {"match_kw", "match"}, {"with_kw", "with"}, {"end_kw", "end"},
                    {"if_kw", "if"}, {"then_kw", "then"}, {"else_kw", "else"}, {"prop_kw", "Prop"}, {"type_kw", "Type"}};
                auto it = m.find(x.kind);
                s = it == m.end() ? "" : it->second;
            }
            out += (first ? "" : " ") + s;
            first = false;
        }
        const auto b2 = out.find_first_not_of(" \t\n\r");
        if (b2 == std::string::npos) return "";
        return out.substr(b2, out.find_last_not_of(" \t\n\r") - b2 + 1);
    }

    R<std::vector<Decl>> one(Decl d, std::size_t at) { return R<std::vector<Decl>>::good({std::move(d)}, at); }

    R<std::vector<Decl>> decl(std::size_t i0) {
        using RD = R<std::vector<Decl>>;
        const std::size_t i = skip(i0);
        if (end(i)) return RD::bad("empty_tokens");
        const Token& h = t[i];
        if (h.kind == "qed") {
            const std::size_t j = skip(i + 1);
            return one(skipped("Qed"), kind(j, "dot") ? j + 1 : i + 1);
        }
        if (h.kind == "proof_kw") {
            std::size_t q = i + 1;
            while (q < t.size() && t[q].kind != "qed") ++q;
            // the tactics: the chunks between dots (braces dropped)
            std::vector<std::size_t> idx;
            for (std::size_t k = i + 1; k < q; ++k)
                if (t[k].kind != "left_brace" && t[k].kind != "right_brace") idx.push_back(k);
            Decl d;
            d.k = Decl::K::Proof;
            std::size_t k = 0;
            while (k < idx.size()) {
                const bool dot = t[idx[k]].kind == "dot";
                std::size_t e = k;
                while (e < idx.size() && (t[idx[e]].kind == "dot") == dot) ++e;
                if (!dot) {
                    std::string s;
                    // tokens_to_string over a (possibly non-contiguous) chunk
                    Toks chunk;
                    for (std::size_t m = k; m < e; ++m) chunk.push_back(t[idx[m]]);
                    P sub{chunk};
                    s = sub.tokens_to_string(0, chunk.size());
                    if (!s.empty()) d.proof.push_back(s);
                }
                k = e;
            }
            const std::size_t j = skip(q);
            if (kind(j, "qed") && kind(j + 1, "dot")) return one(d, j + 2);
            if (kind(j, "qed")) return one(d, j + 1);
            return one(d, q);
        }
        static const std::vector<std::string> dotted = {"Intros", "Intros.", "Rewrite", "reflexivity", "Split", "Left", "Right", "Apply",
                                                        "Assumption", "tauto", "Goal", "Auto", "Trivial", "Eauto", "Exact", "Cut",
                                                        "Generalize", "Elim", "Case", "Induction", "Recursive", "Abort", "intros",
                                                        "rewrite", "split", "left", "right", "apply", "assumption", "exact", "elim",
                                                        "case", "induction", "destruct"};
        static const std::vector<std::string> undotted = {"intros", "rewrite", "split", "left", "right", "apply", "assumption",
                                                          "exact", "elim", "case", "induction", "destruct"};
        if (h.kind == "ident" && kind(i + 1, "dot") && std::find(dotted.begin(), dotted.end(), h.text) != dotted.end())
            return one(skipped(h.text), i + 2);
        if (h.kind == "ident" && std::find(undotted.begin(), undotted.end(), h.text) != undotted.end()) {
            const std::size_t j = to_dot(i + 1);
            return one(skipped(h.text), kind(j, "dot") ? j + 1 : j);
        }
        if (h.kind == "inductive_kw") {
            const std::size_t j = skip(i + 1);
            if (!ident(j)) return RD::bad("expected_name_after_inductive");
            const std::string name = t[j].text;
            auto ps = decl_params(j + 1);
            if (!ps.ok) return RD::bad(ps.err);
            std::size_t r2 = ps.at;
            T arity;
            {
                const std::size_t c = skip(r2);
                if (kind(c, "colon")) {
                    std::size_t k = c + 1;
                    while (k < t.size() && t[k].kind != "assign") ++k;
                    // its arity (indices -> sort), kept for its elimination principles
                    Toks sub(t.begin() + static_cast<long>(c + 1), t.begin() + static_cast<long>(k));
                    P q{sub};
                    auto ar = q.expr(0);
                    if (ar.ok && q.skip(ar.at) >= sub.size()) arity = ar.v;
                    r2 = k;
                }
            }
            const std::size_t a = skip(r2);
            if (!kind(a, "assign")) return RD::bad("expected_assign_after_inductive " + name);
            auto cs = constructors(a + 1);
            if (!cs.ok) return RD::bad(cs.err);
            const std::size_t d = skip(cs.at);
            if (!kind(d, "dot")) return RD::bad("expected_dot_after_inductive " + name);
            Decl x;
            x.k = Decl::K::Data;
            x.name = name;
            x.binders = ps.v;
            x.constructors = cs.v;
            x.type = arity;
            return one(x, d + 1);
        }
        static const std::vector<std::string> defs = {"definition", "theorem", "lemma", "fact", "remark", "fixpoint", "hypothesis", "variable"};
        if (std::find(defs.begin(), defs.end(), h.kind) != defs.end()) return def_theorem(i + 1, h.kind == "fixpoint");
        if (h.kind == "axiom") return def_theorem(i + 1, false);
        if (h.kind == "ident" && (h.text == "Variables" || h.text == "End")) {
            const std::size_t j = to_dot(i + 1);
            return one(skipped(h.text), kind(j, "dot") ? j + 1 : j);
        }
        if (h.kind == "section" || h.kind == "module") {
            const std::size_t j = to_dot(i + 1);
            return one(skipped(h.kind), kind(j, "dot") ? j + 1 : j);
        }
        if (h.kind == "import" || h.kind == "import_kw" || h.kind == "require") {
            std::size_t j = i + 1;
            if (h.kind == "require") {
                const std::size_t s = skip(j);
                if (kind(s, "import_kw")) j = s + 1;
            }
            auto n = module_name(j);
            if (!n.ok) return RD::bad(h.kind == "require" ? "invalid_require" : "invalid_import");
            Decl d;
            d.k = Decl::K::Import;
            d.name = n.v;
            return one(d, after_optional_dot(n.at));
        }
        if (h.kind == "notation") {
            const std::size_t s = skip(i + 1);
            if (!kind(s, "string")) return RD::bad("invalid_notation");
            const std::size_t a = skip(s + 1);
            if (!kind(a, "assign")) return RD::bad("invalid_notation");
            const std::size_t j = to_dot(a + 1);
            return one(skipped("notation"), kind(j, "dot") ? j + 1 : j);
        }
        if (h.kind == "check_kw" || h.kind == "eval_kw" || h.kind == "search_kw" || h.kind == "print_kw") {
            std::size_t j = i + 1;
            if (h.kind == "eval_kw") {
                const std::size_t s = skip(j);
                if (ident(s) && t[s].text == "compute" && kind(s + 1, "in")) j = s + 2;
                else if (ident(s) && t[s].text == "compute") j = s + 1;
            }
            auto e = expr(j);
            if (!e.ok) return RD::bad(e.err);
            Decl d;
            d.k = Decl::K::Command;
            d.command = h.kind;
            d.expr = e.v;
            return one(d, after_optional_dot(e.at));
        }
        if (h.kind == "ident") {
            const std::string name = h.text;
            const std::size_t c = skip(i + 1);
            if (kind(c, "colon")) {
                auto ty = expr(c + 1);
                if (!ty.ok) return RD::bad("invalid_type_sig");
                Decl d;
                d.k = Decl::K::TypeSig;
                d.name = name;
                d.type = ty.v;
                return one(d, after_optional_dot(ty.at));
            }
            auto bs = binders(i + 1);
            if (!bs.ok) return RD::bad("unrecognized_decl");
            const std::size_t a = skip(bs.at);
            if (!kind(a, "assign")) return RD::bad("unrecognized_decl");
            auto e = expr(a + 1);
            if (!e.ok) return RD::bad(e.err);
            Decl d;
            d.k = Decl::K::Value;
            d.name = name;
            d.binders = bs.v;
            d.expr = e.v;
            return one(d, after_optional_dot(e.at));
        }
        return RD::bad("unrecognized_decl");
    }

    R<std::vector<Decl>> def_theorem(std::size_t i0, bool is_fixpoint) {
        using RD = R<std::vector<Decl>>;
        auto skip_unknown = [&](std::size_t from) {
            const std::size_t j = to_dot(from);
            return one(skipped("unknown"), kind(j, "dot") ? j + 1 : j);
        };
        const std::size_t i = skip(i0);
        if (!ident(i)) return skip_unknown(i0);
        const std::string fname = t[i].text;
        auto [bare, after_bare] = bare_binders(i + 1);
        auto ps = decl_params(after_bare);
        if (!ps.ok) return RD::bad(ps.err);
        std::vector<std::pair<std::string, T>> all = bare;
        all.insert(all.end(), ps.v.begin(), ps.v.end());
        Decl d;
        d.k = Decl::K::Value;
        d.name = fname;
        d.binders = all;
        d.is_fixpoint = is_fixpoint;
        const std::size_t c = skip(ps.at);
        if (kind(c, "colon")) {
            auto ty = expr(c + 1, 200);
            if (!ty.ok) return RD::bad(ty.err);
            d.type = ty.v;
            const std::size_t a = skip(ty.at);
            if (kind(a, "assign")) {
                auto e = expr(a + 1);
                if (!e.ok) return RD::bad(e.err);
                d.expr = e.v;
                return one(d, after_optional_dot(e.at));
            }
            if (kind(a, "dot")) return one(d, a + 1);
            return one(d, ty.at);
        }
        if (kind(c, "assign")) {
            auto e = expr(c + 1);
            if (!e.ok) return RD::bad(e.err);
            d.expr = e.v;
            return one(d, after_optional_dot(e.at));
        }
        if (kind(c, "dot")) return one(d, c + 1);
        return skip_unknown(i0);
    }

    std::pair<std::vector<std::pair<std::string, T>>, std::size_t> bare_binders(std::size_t i0) {
        std::vector<std::pair<std::string, T>> acc;
        std::size_t i = i0;
        while (true) {
            const std::size_t j = skip(i);
            if (!ident(j)) return {acc, i};
            const std::string name = t[j].text;
            const std::size_t n = skip(j + 1);
            if (ident(n) || kind(n, "assign") || kind(n, "left_paren")) {
                acc.emplace_back(name, var("Any"));
                i = j + 1;
                continue;
            }
            return {acc, i};
        }
    }

    R<std::vector<std::pair<std::string, T>>> decl_params(std::size_t i0) {
        using RP = R<std::vector<std::pair<std::string, T>>>;
        std::vector<std::pair<std::string, T>> acc;
        std::size_t i = skip(i0);
        while (kind(i, "left_paren")) {
            auto [names, r] = binder_names(i + 1);
            if (!kind(r, "colon")) return RP::bad("invalid_binder");
            auto ty = expr(r + 1);
            if (!ty.ok || !kind(ty.at, "right_paren")) return RP::bad("invalid_param_type");
            for (const auto& n : names) acc.emplace_back(n, ty.v);
            i = skip(ty.at + 1);
        }
        return RP::good(acc, i);
    }

    R<std::vector<Decl::DataConstructor>> constructors(std::size_t i0) {
        using RC = R<std::vector<Decl::DataConstructor>>;
        std::vector<Decl::DataConstructor> acc;
        std::size_t i = i0;
        while (true) {
            const std::size_t j = skip(i);
            if (kind(j, "pipe")) {
                auto c = constructor(j + 1);
                if (!c.ok) return RC::bad(c.err);
                acc.push_back(c.v);
                i = c.at;
                continue;
            }
            if (kind(j, "dot")) return RC::good(acc, j);
            auto c = constructor(j);  // a single constructor without a pipe
            if (c.ok) {
                acc.push_back(c.v);
                return RC::good(acc, c.at);
            }
            return RC::good(acc, j);
        }
    }
    /// after the pipe (or the first token, without one)
    R<Decl::DataConstructor> constructor(std::size_t i0) {
        using RC = R<Decl::DataConstructor>;
        const std::size_t i = skip(i0);
        if (!ident(i)) return RC::bad("expected_constructor_name");
        Decl::DataConstructor c;
        c.name = t[i].text;
        auto ps = decl_params(i + 1);
        if (!ps.ok) return RC::bad(ps.err);
        c.params = ps.v;
        const std::size_t k = skip(ps.at);
        if (kind(k, "colon")) {
            auto ty = expr(k + 1);
            if (!ty.ok) return RC::bad(ty.err);
            c.type = ty.v;
            return RC::good(c, ty.at);
        }
        return RC::good(c, ps.at);
    }

    std::pair<std::vector<std::string>, std::size_t> binder_names(std::size_t i) {
        std::vector<std::string> acc;
        i = skip(i);
        while (ident(i)) {
            acc.push_back(t[i].text);
            i = skip(i + 1);
        }
        return {acc, i};
    }

    R<std::vector<std::pair<std::string, T>>> forall_binders(std::size_t i0) {
        using RB = R<std::vector<std::pair<std::string, T>>>;
        std::vector<std::pair<std::string, T>> acc;
        std::size_t i = i0;
        while (true) {
            const std::size_t j = skip(i);
            if (kind(j, "left_paren")) {
                auto [names, r] = binder_names(j + 1);
                const std::size_t c = skip(r);
                if (!kind(c, "colon")) return RB::good(acc, j);
                auto ty = expr(c + 1);
                if (!ty.ok) return RB::good(acc, j);
                const std::size_t rp = skip(ty.at);
                if (!kind(rp, "right_paren")) return RB::good(acc, j);
                for (const auto& n : names) acc.emplace_back(n, ty.v);
                i = rp + 1;
                continue;
            }
            if (ident(j)) {
                const std::string name = t[j].text;
                const std::size_t c = skip(j + 1);
                if (kind(c, "colon")) {
                    auto ty = expr(c + 1);
                    if (ty.ok) {
                        acc.emplace_back(name, ty.v);
                        i = ty.at;
                        continue;
                    }
                }
                acc.emplace_back(name, var("Any"));
                i = j + 1;
                continue;
            }
            return RB::good(acc, j);
        }
    }

    // ---------------------------------------------------------------- expressions
    static int precedence(const std::string& op) {
        if (op == "match" || op == "forall" || op == "fun" || op == "exists") return 200;
        if (op == ":") return 100;
        if (op == "->") return 99;
        if (op == "<->") return 90;
        if (op == "\\/") return 85;
        if (op == "/\\") return 80;
        if (op == "=" || op == "<>" || op == "<=" || op == ">=" || op == "<" || op == ">") return 70;
        if (op == "::") return 60;
        if (op == "+" || op == "-") return 50;
        if (op == "*" || op == "/") return 40;
        if (op == "..") return 30;
        return 110;
    }
    static bool right_assoc(const std::string& op) { return op == "->" || op == "<->" || op == "\\/" || op == "/\\" || op == "::"; }

    R<T> expr(std::size_t i, int prec = 120) {
        auto l = prefix(i);
        if (!l.ok) return l;
        return infix(l.at, l.v, prec);
    }
    R<T> infix(std::size_t i, T left, int prec) {
        while (true) {
            const std::size_t j = skip(i);
            if (end(j)) return R<T>::good(left, i);
            const Token& tok = t[j];
            std::string op;
            if (tok.kind == "operator") op = tok.text;
            else if (tok.kind == "cons") op = "::";
            else if (tok.kind == "and_kw") op = "/\\";
            else if (tok.kind == "or_kw") op = "\\/";
            else if (tok.kind == "iff") op = "<->";
            else if (tok.kind == "arrow") op = "->";
            else if (tok.kind == "colon") op = ":";
            else return R<T>::good(left, i);
            const int p = precedence(op);
            if (p > prec) return R<T>::good(left, i);
            auto right = expr(j + 1, right_assoc(op) ? p : p - 1);
            if (!right.ok) return right;
            if (op == "->") left = pi("_", left, right.v);
            else if (op == ":") left = app(var("cast"), app(left, right.v));
            else left = app(app(var(op), left), right.v);
            i = right.at;
        }
    }
    R<T> prefix(std::size_t i0) {
        const std::size_t i = skip(i0);
        if (kind(i, "fun_kw")) {
            auto bs = binders(i + 1);
            if (!bs.ok || !(kind(bs.at, "arrow") || kind(bs.at, "fat_arrow"))) return R<T>::bad("expected_arrow_in_lambda");
            auto body = expr(bs.at + 1, precedence("fun"));
            if (!body.ok) return body;
            return R<T>::good(lambda(bs.v, body.v), body.at);
        }
        if (kind(i, "forall") || kind(i, "exists")) {
            const bool fa = kind(i, "forall");
            auto bs = forall_binders(i + 1);
            if (!bs.ok) return R<T>::bad(bs.err);
            const std::size_t c = skip(bs.at);
            if (!kind(c, "comma")) return R<T>::bad(fa ? "expected_comma_in_forall" : "expected_comma_in_exists");
            auto body = expr(c + 1, 200);
            if (!body.ok) return body;
            T acc = body.v;
            for (auto it = bs.v.rbegin(); it != bs.v.rend(); ++it) {
                if (fa) acc = pi(it->first, it->second, acc);
                else acc = app(app(var("Exists"), it->second), lambda({{it->first, it->second}}, acc));
            }
            return R<T>::good(acc, body.at);
        }
        if (kind(i, "operator") && t[i].text == "~") {
            auto e = expr(i + 1, 90);
            if (!e.ok) return e;
            return R<T>::good(app(var("not"), e.v), e.at);
        }
        if (kind(i, "match_kw")) {
            auto e = expr(i + 1);
            if (!e.ok) return e;
            if (!kind(e.at, "with_kw")) return R<T>::bad("match: expected with");
            auto bs = branches(e.at + 1);
            if (!bs.ok) return R<T>::bad(bs.err);
            if (!kind(bs.at, "end_kw")) return R<T>::bad("match: expected end");
            return R<T>::good(case_(e.v, bs.v), bs.at + 1);
        }
        if (kind(i, "if_kw")) {
            auto c = expr(i + 1);
            if (!c.ok) return c;
            if (!kind(c.at, "then_kw")) return R<T>::bad("if: expected then");
            auto th = expr(c.at + 1);
            if (!th.ok) return th;
            if (!kind(th.at, "else_kw")) return R<T>::bad("if: expected else");
            auto el = expr(th.at + 1);
            if (!el.ok) return el;
            return R<T>::good(case_(c.v, {{binder_cons("true", {}), th.v}, {binder_cons("false", {}), el.v}}), el.at);
        }
        if (kind(i, "let")) {
            auto [names, r] = binder_names(i + 1);
            if (names.size() != 1) return R<T>::bad("expected_name_in_let");
            const std::size_t a = skip(r);
            if (!kind(a, "assign")) return R<T>::bad("expected_assign_in_let");
            auto e1 = expr(a + 1);
            if (!e1.ok) return e1;
            const std::size_t in = skip(e1.at);
            if (!kind(in, "in")) return R<T>::bad("expected_in_after_let");
            auto e2 = expr(in + 1);
            if (!e2.ok) return e2;
            return R<T>::good(let({{names[0], e1.v}}, e2.v), e2.at);
        }
        auto f = atom(i0);
        if (!f.ok) return f;
        T acc = f.v;
        std::size_t at = f.at;
        while (true) {
            auto a = atom(at);
            if (!a.ok) break;
            acc = app(acc, a.v);
            at = a.at;
        }
        return R<T>::good(acc, at);
    }
    R<T> atom(std::size_t i0) {
        const std::size_t i = skip(i0);
        if (end(i)) return R<T>::bad("not_an_expr_atom");
        const Token& h = t[i];
        if (h.kind == "ident") return R<T>::good(var(h.text), i + 1);
        if (h.kind == "type_kw") return R<T>::good(universe(0), i + 1);
        if (h.kind == "prop_kw") return R<T>::good(universe(-1), i + 1);
        if (h.kind == "number") return R<T>::good(number(h.number), i + 1);
        if (h.kind == "string") return R<T>::good(string_lit(h.text), i + 1);
        if (h.kind == "left_paren") {
            auto e = expr(i + 1);
            if (e.ok && kind(e.at, "comma")) return tuple({e.v}, e.at + 1);
            if (e.ok && kind(e.at, "right_paren")) return R<T>::good(e.v, e.at + 1);
            return R<T>::bad("expected_right_paren_expr");
        }
        return R<T>::bad("not_an_expr_atom");
    }
    R<T> tuple(std::vector<T> acc, std::size_t i) {
        while (true) {
            auto e = expr(i);
            if (!e.ok) return R<T>::bad("expected_right_paren_in_tuple");
            acc.push_back(e.v);
            if (kind(e.at, "comma")) {
                i = e.at + 1;
                continue;
            }
            if (kind(e.at, "right_paren")) {
                T r;
                for (auto it = acc.rbegin(); it != acc.rend(); ++it) r = r ? app(app(var("pair"), *it), r) : *it;
                return R<T>::good(r, e.at + 1);
            }
            return R<T>::bad("expected_right_paren_in_tuple");
        }
    }
    R<std::vector<std::pair<std::string, T>>> binders(std::size_t i0) {
        using RB = R<std::vector<std::pair<std::string, T>>>;
        std::vector<std::pair<std::string, T>> acc;
        std::size_t i = skip(i0);
        while (true) {
            if (ident(i)) {
                const std::string name = t[i].text;
                const std::size_t c = skip(i + 1);
                if (kind(c, "colon")) {
                    auto ty = expr(c + 1);
                    if (ty.ok) {
                        acc.emplace_back(name, ty.v);
                        i = skip(ty.at);
                        continue;
                    }
                }
                acc.emplace_back(name, var("Any"));
                i = skip(i + 1);
                continue;
            }
            if (kind(i, "left_paren")) {
                auto [names, r] = binder_names(i + 1);
                if (!kind(r, "colon")) return RB::bad("invalid_binder");
                auto ty = expr(r + 1);
                if (!ty.ok || !kind(ty.at, "right_paren")) return RB::bad("invalid_binder_type");
                for (const auto& n : names) acc.emplace_back(n, ty.v);
                i = skip(ty.at + 1);
                continue;
            }
            return RB::good(acc, i);
        }
    }
    R<std::vector<std::pair<T, T>>> branches(std::size_t i0) {
        using RB = R<std::vector<std::pair<T, T>>>;
        std::vector<std::pair<T, T>> acc;
        std::size_t i = skip(i0);
        while (kind(i, "pipe")) {
            auto p = pattern(i + 1);
            if (!p.ok || !kind(p.at, "fat_arrow")) return RB::bad("expected_arrow_in_branch");
            auto b = expr(p.at + 1);
            if (!b.ok) return RB::bad(b.err);
            acc.emplace_back(p.v, b.v);
            i = skip(b.at);
        }
        return RB::good(acc, i);
    }
    R<T> pattern(std::size_t i0) {
        const std::size_t i = skip(i0);
        if (kind(i, "number")) return R<T>::good(number(t[i].number), i + 1);
        if (kind(i, "string")) return R<T>::good(string_lit(t[i].text), i + 1);
        if (ident(i)) {
            const std::string cname = t[i].text;
            std::vector<T> args;
            std::size_t k = i + 1;
            while (true) {
                const std::size_t j = skip(k);
                if (ident(j)) {
                    args.push_back(var(t[j].text));
                    k = j + 1;
                    continue;
                }
                if (kind(j, "left_paren")) {
                    auto p = pattern(j);
                    if (!p.ok) return p;
                    args.push_back(p.v);
                    k = p.at;
                    continue;
                }
                break;
            }
            const std::size_t c = skip(k);
            if (kind(c, "cons")) {
                auto right = pattern(c + 1);
                if (!right.ok) return right;
                return R<T>::good(binder_cons("::", {binder_cons(cname, args), right.v}), right.at);
            }
            return R<T>::good(binder_cons(cname, args), c);
        }
        if (kind(i, "left_paren")) {
            auto p = pattern(i + 1);
            if (p.ok && kind(p.at, "right_paren")) return R<T>::good(p.v, p.at + 1);
            return R<T>::bad("expected_right_paren_pattern");
        }
        return R<T>::bad("invalid_pattern");
    }
};

}  // namespace

ParseResult parse_module(const std::vector<Token>& tokens) {
    P p{tokens};
    auto r = p.module();
    ParseResult out;
    out.ok = r.ok;
    out.error = r.err;
    out.module = r.v;
    out.rest = r.at;
    return out;
}

ParseResult parse_expression(const std::vector<Token>& tokens) {
    P p{tokens};
    auto r = p.expr(0);
    ParseResult out;
    out.ok = r.ok;
    out.error = r.err;
    out.expr = r.v;
    out.rest = r.at;
    return out;
}

ParseResult parse_declaration(const std::vector<Token>& tokens) {
    P p{tokens};
    auto r = p.decl(0);
    ParseResult out;
    out.ok = r.ok;
    out.error = r.err;
    out.decls = r.v;
    out.rest = r.at;
    return out;
}

}  // namespace christine
