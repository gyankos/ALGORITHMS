// formallogic -- Christine: the tactics (lib/christine/tactics.ex), function by function.
// A proof state is a list of goals (a context and a type) and a reconstructor, which builds
// the proof term from the proofs of the goals left.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <regex>
#include <set>

#include "christine/christine.hpp"

namespace christine {

namespace {

using Goal = std::pair<Ctx, T>;
using Rec = std::function<T(std::vector<T>)>;

std::string trim(const std::string& s) {
    const auto b = s.find_first_not_of(" \t\n\r");
    if (b == std::string::npos) return "";
    return s.substr(b, s.find_last_not_of(" \t\n\r") - b + 1);
}
std::string trim_trailing_dot(std::string s) {
    while (!s.empty() && s.back() == '.') s.pop_back();
    return s;
}
bool starts(const std::string& s, const std::string& p) { return s.rfind(p, 0) == 0; }
bool ends(const std::string& s, const std::string& p) { return s.size() >= p.size() && s.compare(s.size() - p.size(), p.size(), p) == 0; }
std::vector<std::string> split_ws(const std::string& s) {
    std::vector<std::string> out;
    std::string cur;
    bool any = false;
    for (char c : s) {
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            if (any) out.push_back(cur);
            cur.clear();
            any = false;
            continue;
        }
        cur += c;
        any = true;
    }
    if (any) out.push_back(cur);
    if (out.empty()) out.push_back("");  // String.split("", ~r/\s+/) is [""]
    return out;
}

std::string q(const std::string& s) { return "\"" + s + "\""; }

TacticResult fail(const ProofState& ps, const std::string& reason) { return TacticResult{false, ps, reason}; }
TacticResult good(ProofState ps) { return TacticResult{true, std::move(ps), {}}; }

T rec_one(const std::vector<T>& h) {
    if (h.size() != 1) throw Crash("no function clause matching in the reconstructor (" + std::to_string(h.size()) + " holes)");
    return h[0];
}

/// The parsed tactic
struct Tac {
    std::string kind;  // intro intros simpl ring exact apply induction destruct rewrite discriminate inversion assert unfold reflexivity split intuition assumption left exists right unknown
    std::string arg;
    std::vector<std::string> names;
    std::vector<std::pair<std::string, std::string>> with;
    bool has_with = false;
    bool backward = false;
    bool has_segments = false;
    std::vector<std::vector<std::string>> segments;
    std::string type;  // assert
    bool has_arg = false;
};

std::vector<std::pair<std::string, std::string>> with_args(const std::string& args_str) {
    std::vector<std::pair<std::string, std::string>> out;
    static const std::regex comma(R"(,\s*)"), assign(R"(\s*:=\s*)");
    std::sregex_token_iterator it(args_str.begin(), args_str.end(), comma, -1), endi;
    for (; it != endi; ++it) {
        const std::string s = *it;
        std::vector<std::string> kv(std::sregex_token_iterator(s.begin(), s.end(), assign, -1), std::sregex_token_iterator());
        if (kv.size() == 2) out.emplace_back(trim(kv[0]), trim(kv[1]));
    }
    return out;
}

std::vector<std::vector<std::string>> segments_of(std::string names_str) {
    names_str = trim(names_str);
    if (starts(names_str, "[") && ends(names_str, "]")) names_str = names_str.substr(1, names_str.size() - 2);
    std::vector<std::vector<std::string>> segs;
    std::size_t from = 0;
    while (true) {
        const auto bar = names_str.find('|', from);
        const std::string s = names_str.substr(from, bar == std::string::npos ? std::string::npos : bar - from);
        std::vector<std::string> names;
        for (const auto& w : split_ws(s)) {
            const std::string t = trim(w);
            if (!t.empty()) names.push_back(t);
        }
        segs.push_back(names);
        if (bar == std::string::npos) break;
        from = bar + 1;
    }
    return segs;
}

std::optional<std::pair<std::string, std::string>> split_as(const std::string& body) {
    static const std::regex as(R"(\s+as\s+)");
    std::smatch m;
    if (std::regex_search(body, m, as)) return std::make_pair(body.substr(0, static_cast<std::size_t>(m.position(0))), m.suffix().str());
    return std::nullopt;
}

std::optional<std::pair<std::string, std::string>> find_balanced_colon(const std::string& s) {
    int level = 0;
    // (codepoints in the original; ASCII here suffices: the position is a byte offset of ':')
    for (std::size_t i = 0; i < s.size(); ++i) {
        if (s[i] == '(') ++level;
        else if (s[i] == ')') --level;
        else if (s[i] == ':' && level == 0) return std::make_pair(s.substr(0, i), s.substr(i + 1));
    }
    return std::nullopt;
}

Tac parse_tactic(const std::string& str0) {
    const std::string str = trim(str0);
    Tac t;
    auto rest = [&](std::size_t n) { return trim_trailing_dot(trim(str.substr(n))); };
    if (starts(str, "intro ")) { t.kind = "intro"; t.arg = rest(6); return t; }
    if (starts(str, "intros ")) {
        t.kind = "intros";
        for (const auto& w : split_ws(trim(str.substr(7)))) t.names.push_back(trim_trailing_dot(w));
        return t;
    }
    if (str == "intros" || str == "intros.") { t.kind = "intros"; return t; }
    if (str == "simpl" || str == "simpl.") { t.kind = "simpl"; return t; }
    if (str == "ring" || str == "ring.") { t.kind = "ring"; return t; }
    if (starts(str, "exact ")) { t.kind = "exact"; t.arg = rest(6); return t; }
    static const std::regex with(R"(^(.*?)\s+with\s+\((.*?)\)$)");
    if (starts(str, "apply ")) {
        t.kind = "apply";
        const std::string body = rest(6);
        std::smatch m;
        if (std::regex_match(body, m, with)) {
            t.arg = trim(m[1].str());
            t.with = with_args(m[2].str());
            t.has_with = true;
        } else {
            t.arg = body;
        }
        return t;
    }
    if (starts(str, "induction ") || starts(str, "destruct ")) {
        t.kind = starts(str, "induction ") ? "induction" : "destruct";
        const std::string body = rest(t.kind == "induction" ? 10 : 9);
        if (auto p = split_as(body)) {
            t.arg = trim(p->first);
            t.segments = segments_of(p->second);
            t.has_segments = true;
        } else {
            t.arg = trim(body);
        }
        return t;
    }
    if (starts(str, "rewrite ")) {
        t.kind = "rewrite";
        std::string body = rest(8);
        t.backward = starts(body, "<-");
        if (t.backward) body = trim(body.substr(2));
        std::smatch m;
        if (std::regex_match(body, m, with)) {
            t.arg = trim(m[1].str());
            t.with = with_args(m[2].str());
            t.has_with = true;
        } else {
            t.arg = body;
        }
        return t;
    }
    static const std::regex disc(R"(^\s*discriminate\b)"), disc_h(R"(discriminate\s+([^\s\.]+))");
    if (std::regex_search(str, disc)) {
        t.kind = "discriminate";
        std::smatch m;
        if (std::regex_search(str, m, disc_h)) {
            t.arg = m[1].str();
            t.has_arg = true;
        }
        return t;
    }
    if (starts(str, "inversion ")) { t.kind = "inversion"; t.arg = rest(10); return t; }
    if (starts(str, "assert ")) {
        const std::string body = rest(7);
        if (starts(body, "(") && ends(body, ")")) {
            if (auto p = find_balanced_colon(body.substr(1, body.size() - 2))) {
                t.kind = "assert";
                t.arg = trim(p->first);
                t.type = trim(p->second);
                return t;
            }
            t.kind = "unknown";
            return t;
        }
        const auto c = body.find(':');
        if (c != std::string::npos) {
            t.kind = "assert";
            t.arg = trim(body.substr(0, c));
            t.type = trim(body.substr(c + 1));
            return t;
        }
        t.kind = "unknown";
        return t;
    }
    if (starts(str, "unfold ")) { t.kind = "unfold"; t.arg = rest(7); return t; }
    if (!options().original_desugaring) {
        // (not in the original) change T: the goal, convertible, written as T (Matita: change with);
        // elim x: induction on x (Coq 6.3's Elim, Matita's elim)
        if (starts(str, "change ")) {
            std::string b = rest(7);
            if (starts(b, "with ")) b = trim(b.substr(5));
            t.kind = "change";
            t.arg = b;
            return t;
        }
        if (starts(str, "elim ")) {
            t.kind = "induction";
            t.arg = rest(5);
            return t;
        }
    }
    if (str == "reflexivity" || str == "reflexivity.") { t.kind = "reflexivity"; return t; }
    if (str == "split" || str == "split.") { t.kind = "split"; return t; }
    if (str == "intuition" || str == "intuition.") { t.kind = "intuition"; return t; }
    if (str == "assumption" || str == "assumption.") { t.kind = "assumption"; return t; }
    if (str == "left" || str == "left.") { t.kind = "left"; return t; }
    if (starts(str, "exists ")) { t.kind = "exists"; t.arg = rest(7); return t; }
    if (str == "right" || str == "right.") { t.kind = "right"; return t; }
    t.kind = "unknown";
    return t;
}

/// parse_and_eval: lex, layout, parse an expression, desugar it
std::variant<T, std::string> parse_and_eval(const std::string& str, const Env& env) {
    auto lexed = lex(str);
    if (auto* e = std::get_if<std::string>(&lexed)) return "{:error, " + q(*e) + "}";
    auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
    if (!p.ok) return "{:error, :" + p.error + "}";
    return desugar_expression(p.expr, env);
}

Env with_goal_ctx(const Env& env, const Ctx& ctx) {
    Env e = env;
    e.ctx = ctx;
    return e;
}

// ---------------------------------------------------------------- matching and rewriting

T unfold_number_named(const Env& env, long long n) {
    std::string succ = "Succ", zero = "Zero";
    for (const auto& [k, v] : env.env.map())
        if (ends(k, ".Succ") || k == "Succ") {
            succ = k;
            break;
        }
    for (const auto& [k, v] : env.env.map())
        if (ends(k, ".Zero") || k == "Zero") {
            zero = k;
            break;
        }
    T t = var(zero);
    for (long long i = 0; i < n; ++i) t = app(var(succ), t);
    return t;
}

using Bindings = std::map<std::string, T>;

std::optional<Bindings> try_match(const Env& env, const T& target, const T& pattern, const std::vector<std::string>& params, Bindings b = {}) {
    auto eq = [&](const T& x, const T& y) -> std::optional<Bindings> {
        if (equal(env, x, y)) return b;
        return std::nullopt;
    };
    auto in_params = [&](const std::string& n) { return std::find(params.begin(), params.end(), n) != params.end(); };
    if (!pattern) return eq(target, pattern);
    switch (pattern->k) {
        case Node::K::Var: {
            const std::string& n = pattern->name;
            if (in_params(n)) {
                auto it = b.find(n);
                if (it == b.end() || !it->second) {
                    b[n] = target;
                    return b;
                }
                if (equal(env, it->second, target)) return b;
                return std::nullopt;
            }
            if (is(target, Node::K::Var) && names_match(n, target->name)) return b;
            return eq(target, pattern);
        }
        case Node::K::App: {
            if (is(target, Node::K::App)) {
                auto b1 = try_match(env, target->a, pattern->a, params, b);
                if (!b1) return std::nullopt;
                return try_match(env, target->b, pattern->b, params, *b1);
            }
            if (is(target, Node::K::Fixpoint) && !target->args.empty()) {
                std::vector<T> init(target->args.begin(), target->args.end() - 1);
                const T f2 = fixpoint(target->name, target->a, target->b, init);
                auto b1 = try_match(env, f2, pattern->a, params, b);
                if (!b1) return std::nullopt;
                return try_match(env, target->args.back(), pattern->b, params, *b1);
            }
            if (is(target, Node::K::Number)) return try_match(env, unfold_number(target->value), pattern, params, b);
            return eq(target, pattern);
        }
        case Node::K::Inductive:
            if (is(target, Node::K::Inductive)) {
                if (names_match(pattern->ind->name, target->ind->name)) return b;
                return std::nullopt;
            }
            return eq(target, pattern);
        case Node::K::Ind: {
            if (!is(target, Node::K::Ind)) return eq(target, pattern);
            if (!names_match(pattern->ind->name, target->ind->name)) return std::nullopt;
            auto b1 = try_match(env, target->b, pattern->b, params, b);
            if (!b1) return std::nullopt;
            auto b2 = try_match(env, target->a, pattern->a, params, *b1);
            if (!b2) return std::nullopt;
            Bindings acc = *b2;
            for (std::size_t i = 0; i < std::min(target->args.size(), pattern->args.size()); ++i) {
                auto n = try_match(env, target->args[i], pattern->args[i], params, acc);
                if (!n) return std::nullopt;
                acc = *n;
            }
            return acc;
        }
        case Node::K::Lam:
        case Node::K::Pi: {
            if (target && target->k == pattern->k) {
                auto b1 = try_match(env, target->a, pattern->a, params, b);
                if (!b1) return std::nullopt;
                return try_match(env, target->b, pattern->b, params, *b1);
            }
            return eq(target, pattern);
        }
        case Node::K::Constr: {
            if (is(target, Node::K::Constr) && target->index == pattern->index) {
                Bindings acc = b;
                for (std::size_t i = 0; i < std::min(target->args.size(), pattern->args.size()); ++i) {
                    auto n = try_match(env, target->args[i], pattern->args[i], params, acc);
                    if (!n) return std::nullopt;
                    acc = *n;
                }
                return acc;
            }
            if (is(target, Node::K::Number)) return try_match(env, unfold_number(target->value), pattern, params, b);
            return eq(target, pattern);
        }
        case Node::K::Fixpoint: {
            if (is(target, Node::K::Fixpoint)) {
                if (names_match(pattern->name, target->name) && pattern->args.size() == target->args.size()) {
                    Bindings acc = b;
                    for (std::size_t i = 0; i < target->args.size(); ++i) {
                        auto n = try_match(env, target->args[i], pattern->args[i], params, acc);
                        if (!n) return std::nullopt;
                        acc = *n;
                    }
                    return acc;
                }
                return eq(target, pattern);
            }
            if (is(target, Node::K::Var)) {
                if (names_match(pattern->name, target->name)) return b;
                return eq(target, pattern);
            }
            return eq(target, pattern);
        }
        default:
            if (is(target, Node::K::Number)) {
                if (equal(env, unfold_number_named(env, target->value), pattern)) return b;
                return std::nullopt;
            }
            return eq(target, pattern);
    }
}

T replace_expression(const T& target, const T& old, const T& neu, const Env& env, const std::vector<std::string>& params) {
    const T old_norm = old ? normalize(env, old) : old;
    std::optional<Bindings> m;
    if (!options().original_desugaring && params.empty()) {
        // (the rewriting of an instance: its occurrences, up to their normal forms -- not any
        // subterm the lenient conversion relates to it, such as a function's head)
        if (target && deep_equal(normalize(env, target), old_norm)) m = Bindings{};
    } else if (is(old_norm, Node::K::Var)) {
        if (std::find(params.begin(), params.end(), old_norm->name) != params.end()) m = try_match(env, target, old_norm, params);
        else if (equal(env, target, old_norm)) m = Bindings{};
    } else {
        m = try_match(env, target, old_norm, params);
        if (!m && equal(env, target, old_norm)) m = Bindings{};
    }
    if (m) {
        T r = neu;
        for (const auto& [n, v] : *m) r = subst(n, v, r);
        return r;
    }
    if (!target) return target;
    switch (target->k) {
        case Node::K::App: return app(replace_expression(target->a, old, neu, env, params), replace_expression(target->b, old, neu, env, params));
        case Node::K::Pi:
            return pi(target->name, replace_expression(target->a, old, neu, env, params),
                      replace_expression(target->b, old, neu, env.with_ctx(target->name, target->a), params));
        case Node::K::Lam:
            return lam(target->name, replace_expression(target->a, old, neu, env, params),
                       replace_expression(target->b, old, neu, env.with_ctx(target->name, target->a), params));
        case Node::K::Ind: {
            std::vector<T> cs;
            for (const auto& c : target->args) cs.push_back(replace_expression(c, old, neu, env, params));
            return ind_elim(target->ind, replace_expression(target->a, old, neu, env, params), cs, replace_expression(target->b, old, neu, env, params));
        }
        case Node::K::Constr: {
            std::vector<T> as;
            for (const auto& a : target->args) as.push_back(replace_expression(a, old, neu, env, params));
            return constr(target->index, target->ind, as);
        }
        case Node::K::Let: {
            std::vector<std::pair<std::string, T>> ds;
            for (const auto& [n, v] : target->decls) ds.emplace_back(n, replace_expression(v, old, neu, env, params));
            return let(ds, replace_expression(target->b, old, neu, env, params));
        }
        case Node::K::Fixpoint: {
            std::vector<T> as;
            for (const auto& a : target->args) as.push_back(replace_expression(a, old, neu, env, params));
            return fixpoint(target->name, target->a, target->b, as);
        }
        default: return target;
    }
}

std::optional<std::tuple<T, T, std::vector<std::pair<std::string, T>>, Env>> unwrap_eq_from_pi_raw(Env env, T ty) {
    std::vector<std::pair<std::string, T>> params;
    while (true) {
        if (is(ty, Node::K::Pi)) {
            params.emplace_back(ty->name, ty->a);
            env = env.with_ctx(ty->name, ty->a);
            ty = ty->b;
            continue;
        }
        const T r = reduce(env, ty);
        if (is(r, Node::K::Pi)) {
            params.emplace_back(r->name, r->a);
            env = env.with_ctx(r->name, r->a);
            ty = r->b;
            continue;
        }
        if (auto lr = unwrap_eq(r)) return std::make_tuple(lr->first, lr->second, params, env);
        return std::nullopt;
    }
}

bool is_eq_head(const T& t) {
    if (is(t, Node::K::Var)) return names_match("eq", t->name) || names_match("Eq", t->name);
    if (is(t, Node::K::Ind)) return names_match("eq", t->ind->name) || names_match("Eq", t->ind->name);
    if (is(t, Node::K::App)) return is_eq_head(t->a);
    return false;
}
/// the tactics' own unwrap_eq: eq A l r, or eq l r
std::optional<std::pair<T, T>> unwrap_eq_t(const T& t) {
    auto [f, args] = collect_app_args(t);
    if (!is_eq_head(f)) return std::nullopt;
    if (args.size() == 3) return std::make_pair(args[1], args[2]);
    if (args.size() == 2) return std::make_pair(args[0], args[1]);
    return std::nullopt;
}

std::optional<std::pair<int, std::string>> unwrap_constr(const T& t) {
    if (is(t, Node::K::Constr)) return std::make_pair(t->index, t->ind->name);
    if (is(t, Node::K::App)) return unwrap_constr(t->a);
    if (is(t, Node::K::Var)) {
        const std::string& n = t->name;
        if (n == "Zero" || n == "O") return std::make_pair(1, std::string("nat"));
        if (n == "Succ" || n == "S") return std::make_pair(2, std::string("nat"));
        if (n == "false") return std::make_pair(1, std::string("bool"));
        if (n == "true") return std::make_pair(2, std::string("bool"));
    }
    return std::nullopt;
}

/// A proof of `goal` from h : eq A l r, l and r built by different constructors of an inductive
/// type I (no parameters):
///   match h in λ_. D r with eq_refl => I     D y := match y with C_l … => True | _ … => goal
/// (its case is at D l, which is True; its type D r, which is the goal)
std::optional<T> discrimination(const Env& env, const T& h, const T& hty, const T& goal);

bool impossible_eq(const Env& env, const T& l, const T& r) {
    auto vl = unwrap_constr(normalize(env, l)), vr = unwrap_constr(normalize(env, r));
    return vl && vr && vl->first != vr->first && names_match(vl->second, vr->second);
}

// ---------------------------------------------------------------- ring

struct Mono {
    long long coeff = 1;
    std::vector<std::pair<T, long long>> vars;  // sorted by compare
};
using Poly = std::vector<Mono>;

int cmp_vars(const std::vector<std::pair<T, long long>>& a, const std::vector<std::pair<T, long long>>& b) {
    for (std::size_t i = 0; i < std::min(a.size(), b.size()); ++i) {
        if (int c = compare(a[i].first, b[i].first)) return c;
        if (a[i].second != b[i].second) return a[i].second < b[i].second ? -1 : 1;
    }
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    return 0;
}
Mono mono_var(const T& t) {
    Mono m;
    m.vars.emplace_back(t, 1);
    return m;
}
Poly poly_mult(const Poly& p1, const Poly& p2) {
    Poly out;
    for (const auto& a : p1)
        for (const auto& b : p2) {
            Mono m;
            m.coeff = a.coeff * b.coeff;
            m.vars = a.vars;
            for (const auto& [v, k] : b.vars) {
                auto it = std::find_if(m.vars.begin(), m.vars.end(), [&](const auto& x) { return deep_equal(x.first, v); });
                if (it != m.vars.end()) it->second += k;
                else m.vars.emplace_back(v, k);
            }
            std::sort(m.vars.begin(), m.vars.end(), [](const auto& x, const auto& y) { return compare(x.first, y.first) < 0; });
            out.push_back(m);
        }
    return out;
}
Poly poly_normalize(const Poly& p) {
    Poly out;
    for (const auto& m : p) {
        auto it = std::find_if(out.begin(), out.end(), [&](const Mono& x) { return cmp_vars(x.vars, m.vars) == 0; });
        if (it != out.end()) it->coeff += m.coeff;
        else out.push_back(m);
    }
    std::erase_if(out, [](const Mono& m) { return m.coeff == 0; });
    std::sort(out.begin(), out.end(), [](const Mono& a, const Mono& b) { return cmp_vars(a.vars, b.vars) < 0; });
    return out;
}
bool poly_eq(const Poly& a, const Poly& b) {
    if (a.size() != b.size()) return false;
    for (std::size_t i = 0; i < a.size(); ++i)
        if (a[i].coeff != b[i].coeff || cmp_vars(a[i].vars, b[i].vars) != 0) return false;
    return true;
}
bool is_named(const T& t, std::initializer_list<const char*> ns) {
    if (is(t, Node::K::Var)) {
        for (const char* n : ns)
            if (t->name == n) return true;
        return false;
    }
    if (is(t, Node::K::App)) return is_named(t->a, ns);
    return false;
}
bool is_plus(const T& t) { return is_named(t, {"plus", "+", "Coq.plus"}); }
bool is_mult(const T& t) { return is_named(t, {"mult", "*", "Coq.mult"}); }
bool is_succ(const T& t) {
    if (is(t, Node::K::Var)) return ends(t->name, "Succ") || ends(t->name, "S");
    if (is(t, Node::K::Constr)) return t->index == 2 && (t->ind->name == "nat" || t->ind->name == "Coq.nat");
    if (is(t, Node::K::App)) return is_succ(t->a);
    return false;
}
bool is_zero(const T& t) {
    if (is(t, Node::K::Var)) return ends(t->name, "Zero") || ends(t->name, "O");
    if (is(t, Node::K::Constr)) return t->index == 1 && (t->ind->name == "nat" || t->ind->name == "Coq.nat");
    return false;
}
Poly to_poly(const Env& env, const T& e);
Poly to_poly_norm(const Env& env, const T& e) {
    const T n = normalize(env, e);
    if (is(n, Node::K::Number)) return {Mono{n->value, {}}};
    if (is(n, Node::K::App)) {
        const T f = n->a, b = n->b;
        if (is(f, Node::K::App)) {
            if (is_plus(f->a)) {
                Poly p = to_poly(env, f->b), q2 = to_poly(env, b);
                p.insert(p.end(), q2.begin(), q2.end());
                return p;
            }
            if (is_mult(f->a)) return poly_mult(to_poly(env, f->b), to_poly(env, b));
            return {mono_var(normalize(env, e))};
        }
        if (is_succ(f)) {
            Poly p{Mono{1, {}}};
            Poly r = to_poly(env, b);
            p.insert(p.end(), r.begin(), r.end());
            return p;
        }
        return {mono_var(normalize(env, e))};
    }
    if (is_zero(n)) return {};
    if (is_succ(n)) return {Mono{1, {}}};
    return {mono_var(n)};
}
Poly to_poly(const Env& env, const T& e) {
    if (is(e, Node::K::Number)) return {Mono{e->value, {}}};
    if (is(e, Node::K::App)) {
        const T f = e->a, b = e->b;
        if (is(f, Node::K::App)) {
            if (is_plus(f->a)) {
                Poly p = to_poly(env, f->b), q2 = to_poly(env, b);
                p.insert(p.end(), q2.begin(), q2.end());
                return p;
            }
            if (is_mult(f->a)) return poly_mult(to_poly(env, f->b), to_poly(env, b));
            return to_poly_norm(env, e);
        }
        if (is_succ(f)) {
            Poly p{Mono{1, {}}};
            Poly r = to_poly(env, b);
            p.insert(p.end(), r.begin(), r.end());
            return p;
        }
        return {mono_var(normalize(env, e))};
    }
    return to_poly_norm(env, e);
}

// ---------------------------------------------------------------- induction

std::optional<std::string> extract_ind_name(const T& t) {
    if (is(t, Node::K::App)) return extract_ind_name(t->a);
    if (is(t, Node::K::Var)) return t->name;
    if (is(t, Node::K::Inductive)) return t->ind->name;
    return std::nullopt;
}

IndP lookup_ind(const Env& env, const std::string& name) {
    if (const IndP* x = env.env.get(name)) return *x;
    for (const auto& [n, i] : env.env.map())
        if (names_match(n, name)) return i;
    return nullptr;
}

IndP get_inductive_head(const Env& env, const T& ty) {
    const T n = normalize(env, ty);
    if (is(n, Node::K::Inductive)) return n->ind;
    if (is(n, Node::K::Ind)) return n->ind;
    if (is(n, Node::K::App)) return get_inductive_head(env, n->a);
    if (is(n, Node::K::Var)) {
        std::string qualified = n->name;
        if (const auto* mod = env.name_to_mod.get(n->name); mod && *mod != "local") qualified = *mod + "." + n->name;
        if (const IndP* x = env.env.get(qualified)) return *x;
        if (const IndP* x = env.env.get(n->name)) return *x;
        for (const auto& [k, i] : env.env.map())
            if (ends(k, "." + n->name)) return i;
    }
    return nullptr;
}

// (conservative: any variable so named, bound or not)
bool mentions(const std::string& x, const T& t) {
    if (!t) return false;
    if (is(t, Node::K::Var) && t->name == x) return true;
    if (mentions(x, t->a) || mentions(x, t->b)) return true;
    for (const auto& a : t->args)
        if (mentions(x, a)) return true;
    for (const auto& [n, e] : t->decls)
        if (mentions(x, e)) return true;
    return false;
}

std::vector<std::pair<std::string, T>> extract_constructor_binders(Env env, T cty, const IndP& ind, const T& motive,
                                                                   std::vector<std::pair<std::string, T>> acc, const std::string& base,
                                                                   bool gen_ih) {
    // an argument of the type being eliminated (applied to its parameters: list A), its head
    // compared up to qualification -- not a nested occurrence (list tree is not recursive)
    auto is_recursive = [&](const T& d) {
        if (is(d, Node::K::Var)) return d->name == ind->name || (!options().original_desugaring && names_match(d->name, ind->name));
        if (is(d, Node::K::Inductive)) return d->ind->name == ind->name;
        if (is(d, Node::K::App)) {
            if (auto u = unwrap_constr(d->a); u && u->second == ind->name) return true;
            if (options().original_desugaring) return false;
            T h = d;
            while (is(h, Node::K::App)) h = h->a;
            if (is(h, Node::K::Var)) return names_match(h->name, ind->name);
            if (is(h, Node::K::Inductive)) return h->ind->name == ind->name;
        }
        return false;
    };
    // the names, as Coq gives them: the recursive arguments x (or x1, x2, … when several), each
    // followed by its hypothesis IHx (IHx1, …)
    std::size_t recursive_count = 0;
    if (!options().original_desugaring) {
        Env e2 = env;
        for (T c = cty;;) {
            const T n = normalize(e2, c);
            if (!is(n, Node::K::Pi)) break;
            if (is_recursive(n->a)) ++recursive_count;
            e2 = e2.with_ctx(n->name, n->a);
            c = n->b;
        }
    }
    std::size_t recursive_seen = 0;
    std::set<std::string> used;
    for (const auto& [n, t] : acc) used.insert(n);
    while (true) {
        const T n = normalize(env, cty);
        if (!is(n, Node::K::Pi)) return acc;
        const T& d = n->a;
        const bool recursive = is_recursive(d);
        std::string name = n->name;
        if (name == "_" || name.empty()) {
            if (options().original_desugaring) name = acc.empty() ? base : base + std::to_string(acc.size());
            else if (recursive) name = recursive_count > 1 ? base + std::to_string(++recursive_seen) : base;
            else {
                // another argument: a fresh name (not the recursive ones')
                for (std::size_t k = 0;; ++k) {
                    name = k == 0 ? "a" : "a" + std::to_string(k);
                    // (nor one the constructor's type mentions: renaming it would capture)
                    if (!used.contains(name) && name != base && !mentions(name, cty)) break;
                }
            }
        }
        used.insert(name);
        if (recursive && gen_ih) {
            acc.emplace_back(name, d);
            acc.emplace_back("IH" + name, app(motive, var(name)));
        } else {
            acc.emplace_back(name, d);
        }
        env = env.with_ctx(n->name, d);  // (the original binds the name as written, "_" included)
        cty = n->b;
    }
}

std::vector<std::pair<std::string, T>> rename_binders(const std::vector<std::pair<std::string, T>>& binders, const std::vector<std::string>& names) {
    std::vector<std::pair<std::string, T>> out;
    const std::size_t k = std::min(binders.size(), names.size());
    for (std::size_t i = 0; i < k; ++i) out.emplace_back(names[i], binders[i].second);
    for (std::size_t i = names.size(); i < binders.size(); ++i) out.push_back(binders[i]);
    return out;
}

std::vector<std::pair<std::string, T>> fix_ih_binder_types(const std::vector<std::pair<std::string, T>>& orig, const std::vector<std::pair<std::string, T>>& renamed) {
    std::map<std::string, std::string> m;
    for (std::size_t i = 0; i < std::min(orig.size(), renamed.size()); ++i)
        if (orig[i].first != renamed[i].first) m[orig[i].first] = renamed[i].first;
    if (m.empty()) return renamed;
    std::vector<std::pair<std::string, T>> out;
    if (options().original_desugaring) {
        for (const auto& [n, ty] : renamed) {
            T t = ty;
            for (const auto& [o, nn] : m) t = subst(o, var(nn), t);
            out.emplace_back(n, t);
        }
        return out;
    }
    // (a binder scopes over the later ones only: the original renames in every type, its own
    // and earlier ones included, capturing a variable of the context so named)
    for (std::size_t i = 0; i < renamed.size(); ++i) {
        T t = renamed[i].second;
        for (std::size_t j = 0; j < std::min(i, orig.size()); ++j)
            if (orig[j].first != renamed[j].first) t = subst(orig[j].first, var(renamed[j].first), t);
        out.emplace_back(renamed[i].first, t);
    }
    return out;
}

std::vector<std::vector<std::string>> user_names_by_constructor(const IndP& ind, const Tac& tac) {
    const std::size_t n = ind->constrs.size();
    if (tac.has_segments && !tac.segments.empty()) {
        auto u = tac.segments;
        while (u.size() < n) u.emplace_back();
        u.resize(n);
        return u;
    }
    if (n > 1) return std::vector<std::vector<std::string>>(n);
    return {{}};
}

T cty_with_params(const Env& env, T cty, const IndP& ind, const std::vector<T>& params) {
    for (std::size_t i = 0; i < std::min(ind->params.size(), params.size()); ++i) {
        const T n = normalize(env, cty);
        if (is(n, Node::K::Pi)) cty = subst(n->name, params[i], n->b);
    }
    return cty;
}

std::optional<T> discrimination(const Env& env, const T& h, const T& hty, const T& goal) {
    auto [f, args] = collect_app_args(normalize(env, hty));
    const bool eq_head = is_eq_head(f) || (is(f, Node::K::Inductive) && names_match("eq", f->ind->name));
    if (!eq_head || args.size() != 3) return std::nullopt;
    const T l = normalize(env, args[1]), r = normalize(env, args[2]);
    const auto cl = unwrap_constr(l), cr = unwrap_constr(r);
    if (!cl || !cr || cl->first == cr->first || !names_match(cl->second, cr->second)) return std::nullopt;
    const IndP ind = lookup_ind(env, cl->second), eq = lookup_ind(env, "eq"), tru = lookup_ind(env, "True");
    if (!ind || !eq || !tru || !ind->params.empty() || tru->constrs.size() != 1 || eq->constrs.size() != 1) return std::nullopt;
    std::vector<T> cases;
    for (std::size_t k = 0; k < ind->constrs.size(); ++k) {
        // its arguments (each recursive one followed by its induction hypothesis, as Christine's cases take them)
        std::vector<std::string> binders;
        T ct = ind->constrs[k].type;
        for (int i = 0; is(ct, Node::K::Pi); ++i, ct = ct->b) {
            binders.push_back("a" + std::to_string(i));
            if (extract_ind_name(ct->a) == std::optional<std::string>(ind->name) ||
                (extract_ind_name(ct->a) && names_match(*extract_ind_name(ct->a), ind->name)))
                binders.push_back("ih" + std::to_string(i));
        }
        T c = static_cast<int>(k) + 1 == cl->first ? inductive(tru) : goal;
        for (auto b = binders.rbegin(); b != binders.rend(); ++b) c = lam(*b, var("Any"), c);
        cases.push_back(c);
    }
    const T d = ind_elim(ind, lam("_", inductive(ind), universe(-1)), cases, r);
    return ind_elim(eq, lam("_", var("Any"), d), {constr(1, tru, {})}, h);
}

std::optional<std::pair<T, T>> find_variable(const ProofState& ps, const std::string& name) {
    const Env& env = ps.env;
    const Ctx& ctx = ps.goals.front().first;
    if (const auto* c = ctx.find(name)) return std::make_pair(var(name), c->type);
    if (const auto* c = env.ctx.find(name)) return std::make_pair(var(name), c->type);
    // (env.env holds inductives: its first search never matches a constructor or a value)
    if (const auto* c = env.ctx.find_if([&](const std::string& n, const T&) { return ends(n, "." + name); })) {
        const T* v = env.defs.get(c->name);
        return std::make_pair(v ? *v : var(c->name), c->type);
    }
    for (const auto& [n, i] : env.env.map())
        if (ends(n, "." + name)) return std::make_pair(var(n), inductive(i));
    std::optional<std::pair<std::string, T>> g;
    if (const T* ty = env.global_ctx.get(name)) g = std::make_pair(name, *ty);
    else
        for (const auto& [n, ty] : env.global_ctx.map())
            if (ends(n, "." + name)) {
                g = std::make_pair(n, ty);
                break;
            }
    if (g) {
        const T* v = env.defs.get(g->first);
        return std::make_pair(v ? *v : var(g->first), g->second);
    }
    if (const IndP* i = env.env.get(name)) return std::make_pair(var(name), inductive(*i));
    return std::nullopt;
}

std::optional<std::pair<Bindings, std::vector<std::pair<std::string, T>>>> match_goal(const Env& env, const T& goal, T type) {
    std::vector<std::string> params;
    std::vector<std::pair<std::string, T>> acc;
    while (true) {
        const T r = reduce(env, type);
        if (is(r, Node::K::Pi)) {
            params.insert(params.begin(), r->name);
            acc.emplace_back(r->name, r->a);
            type = r->b;
            continue;
        }
        auto b = try_match(env, goal, r, params);
        if (!b) return std::nullopt;
        return std::make_pair(*b, acc);
    }
}

TacticResult solve_goal(const ProofState& ps, const T& term) {
    if (ps.goals.empty()) return fail(ps, ":no_goals_to_solve");
    ProofState n = ps;
    const Rec old = ps.reconstructor;
    n.reconstructor = [old, term](std::vector<T> holes) {
        holes.insert(holes.begin(), term);
        return old(holes);
    };
    n.goals.erase(n.goals.begin());
    if (n.goals.empty()) n.proof_term = n.reconstructor({});
    return good(n);
}

TacticResult apply_parsed(const ProofState& ps, const Tac& tac);

TacticResult apply_ctor(const ProofState& ps, const std::string& cname) {
    Tac t;
    t.kind = "apply";
    t.arg = cname;
    return apply_parsed(ps, t);
}

TacticResult choose_constructor(const ProofState& ps, std::size_t which, const char* err) {
    const Env& env = ps.env;
    const T& current = ps.goals.front().second;
    auto pick = [&](const T& goal) -> std::optional<TacticResult> {
        auto n = extract_ind_name(goal);
        if (!n) return std::nullopt;
        IndP ind = lookup_ind(env, *n);
        if (ind && ind->constrs.size() > which) return apply_ctor(ps, ind->constrs[which].name);
        return fail(ps, err);
    };
    if (extract_ind_name(current)) return *pick(current);
    const T n = normalize(env, current);
    if (auto r = pick(n)) return *r;
    return fail(ps, err);
}

TacticResult apply_parsed(const ProofState& ps, const Tac& tac) {
    if (ps.goals.empty()) throw Crash("no function clause matching in Christine.Tactics.apply_tactic/2 (no goals)");
    const Env& env = ps.env;
    const Ctx ctx = ps.goals.front().first;
    const T current = ps.goals.front().second;
    const std::vector<Goal> rest(ps.goals.begin() + 1, ps.goals.end());
    const Rec old = ps.reconstructor;
    auto with_goals = [&](std::vector<Goal> gs, Rec r) {
        ProofState n = ps;
        n.goals = std::move(gs);
        n.reconstructor = std::move(r);
        return n;
    };
    const std::string& k = tac.kind;

    if (k == "intro") {
        const T r = reduce(env, current);
        if (!is(r, Node::K::Pi)) return fail(ps, ":not_a_pi");
        const std::string x = tac.arg;
        const T a = r->a;
        // (the original keeps the binder's name in the goal: intro y on ∀ x, P x left P x with y
        // in the context)
        const T body = options().original_desugaring || r->name == x ? r->b : subst(r->name, var(x), r->b);
        std::vector<Goal> gs{{ctx.push(x, a), body}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, [old, x, a](std::vector<T> h) {
            if (h.empty()) throw Crash("no function clause matching in the intro reconstructor");
            h[0] = lam(x, a, h[0]);
            return old(h);
        }));
    }
    if (k == "intros") {
        ProofState cur = ps;
        for (const auto& name : tac.names) {
            Tac i;
            i.kind = "intro";
            i.arg = name;
            auto r = apply_parsed(cur, i);
            if (!r.ok) {
                // retry with "intro" (unknown: the same error)
                return fail(ps, r.error);
            }
            cur = r.ps;
        }
        // with no names: `intro` without a name is not a tactic, so nothing more is introduced
        return good(cur);
    }
    if (k == "simpl") {
        std::vector<Goal> gs{{ctx, normalize(env, current)}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, old));
    }
    if (k == "ring") {
        const T n = normalize(env, current);
        if (!n) return fail(ps, ":not_an_equation");
        auto lr = unwrap_eq_t(n);
        if (!lr) return fail(ps, ":not_an_equation");
        const Poly p1 = poly_normalize(to_poly(env, lr->first)), p2 = poly_normalize(to_poly(env, lr->second));
        if (!poly_eq(p1, p2)) return fail(ps, "{:ring_mismatch, …}");
        // (no proof term: with the corrected desugaring, which the kernel checks, refused)
        if (!options().original_desugaring) return fail(ps, "{:no_proof_term, :ring}");
        return solve_goal(ps, var("ring_solved"));
    }
    if (k == "exact") {
        const Env ec = with_goal_ctx(env, ctx);
        auto pe = parse_and_eval(tac.arg, ec);
        if (auto* e = std::get_if<std::string>(&pe)) return fail(ps, *e);
        const T term = std::get<T>(pe);
        const T ty = infer(ec, term);
        if (is_var(ty, "Any") || equal(env, ty, current)) return solve_goal(ps, term);
        return fail(ps, "{:type_mismatch, " + to_string(ty) + ", " + to_string(current) + "}");
    }
    if (k == "apply") {
        const std::string h = trim_trailing_dot(trim(tac.arg));
        auto fv = find_variable(ps, h);
        if (!fv) return fail(ps, "{:variable_not_found, " + q(h) + "}");
        auto [term, ty] = *fv;
        auto mg = match_goal(env, current, ty);
        if (!mg) return fail(ps, ":cannot_apply");
        auto [bindings, args_info] = *mg;
        Bindings fb = bindings;
        for (const auto& [kk, v] : tac.with) {
            auto pe = parse_and_eval(v, with_goal_ctx(env, ctx));
            if (auto* t = std::get_if<T>(&pe)) fb[kk] = *t;
        }
        std::vector<Goal> news;
        std::vector<std::size_t> unbound;  // (by position: anonymous premises share the name "_")
        for (std::size_t k = 0; k < args_info.size(); ++k) {
            const auto& [an, aty] = args_info[k];
            // (the original maps proofs by name: anonymous premises, all "_", got the last proof)
            if (!fb.contains(an) || !fb.at(an) || (an == "_" && !options().original_desugaring)) {
                news.emplace_back(ctx, subst_simultaneous(fb, aty));
                unbound.push_back(k);
            }
        }
        const std::size_t n_new = news.size();
        std::vector<Goal> gs = news;
        gs.insert(gs.end(), rest.begin(), rest.end());
        const T head = term;
        return good(with_goals(gs, [old, n_new, unbound, args_info, fb, head](std::vector<T> holes) {
            const std::size_t cut = std::min(n_new, holes.size());
            std::vector<T> proofs(holes.begin(), holes.begin() + static_cast<long>(cut)), rem(holes.begin() + static_cast<long>(cut), holes.end());
            std::map<std::size_t, T> pm;
            for (std::size_t i = 0; i < std::min(unbound.size(), proofs.size()); ++i) pm[unbound[i]] = proofs[i];
            T f = head;
            for (std::size_t k = 0; k < args_info.size(); ++k) {
                const auto& [an, aty] = args_info[k];
                T v;
                if (options().original_desugaring) {
                    // (by name, as the original)
                    if (auto it = fb.find(an); it != fb.end() && it->second) v = it->second;
                    else
                        for (std::size_t i = unbound.size(); i-- > 0;)
                            if (args_info[unbound[i]].first == an && i < proofs.size()) { v = proofs[i]; break; }
                } else if (auto jt = pm.find(k); jt != pm.end()) v = jt->second;
                else if (auto it = fb.find(an); it != fb.end() && it->second) v = it->second;
                f = app(f, v);
            }
            rem.insert(rem.begin(), f);
            return old(rem);
        }));
    }
    if (k == "reflexivity") {
        auto u = unwrap_eq_from_pi_raw(env, current);
        if (!u) return fail(ps, ":not_an_equality");
        auto& [l, r, params, new_env] = *u;
        if (!equal(new_env, l, r)) return fail(ps, "{:not_reflexive, " + to_string(l) + ", " + to_string(r) + "}");
        T term = app(app(var("eq_refl"), var("Any")), l);
        for (auto it = params.rbegin(); it != params.rend(); ++it) term = lam(it->first, it->second, term);
        return solve_goal(ps, term);
    }
    if (k == "split") {
        auto by_name = [&](const std::string& n) -> std::optional<TacticResult> {
            IndP ind = lookup_ind(env, n);
            if (!ind) return std::nullopt;
            if (ind->constrs.size() == 1) return apply_ctor(ps, ind->constrs[0].name);
            return fail(ps, ":not_a_splitable_goal");
        };
        auto via_normal = [&]() -> TacticResult {
            const T n = normalize(env, current);
            auto name = extract_ind_name(n);
            if (!name) return fail(ps, ":not_an_inductive_type");
            IndP ind = lookup_ind(env, *name);
            if (ind && ind->constrs.size() == 1) return apply_ctor(ps, ind->constrs[0].name);
            return fail(ps, ":not_a_splitable_goal");
        };
        if (auto n = extract_ind_name(current)) {
            if (auto r = by_name(*n)) return *r;
            return via_normal();
        }
        return via_normal();
    }
    if (k == "induction" || k == "destruct") {
        const bool gen_ih = k == "induction";
        const std::string x = tac.arg;
        const auto* found = ctx.find(x);
        if (!found) {
            const T r = reduce(env, current);
            if (is(r, Node::K::Pi) && r->name == x) {
                Tac i;
                i.kind = "intro";
                i.arg = x;
                auto n = apply_parsed(ps, i);
                if (!n.ok) return n;
                Tac again = tac;
                again.kind = "induction";
                return apply_parsed(n.ps, again);
            }
            return fail(ps, "{:variable_not_found, " + q(x) + "}");
        }
        const T ind_ty = found->type;
        IndP ind = get_inductive_head(env, ind_ty);
        if (!ind) return fail(ps, "{:not_an_inductive_type, …}");
        const T motive = lam(x, ind_ty, current);
        const auto unames = user_names_by_constructor(ind, tac);
        std::vector<T> params;
        if (const T n = normalize(env, ind_ty); is(n, Node::K::App)) params = collect_app_args(n).second;
        std::vector<Goal> news;
        const std::size_t nc = std::min(ind->constrs.size(), unames.size());
        for (std::size_t c = 0; c < nc; ++c) {
            const auto& con = ind->constrs[c];
            const T cty = cty_with_params(env, con.type, ind, params);
            const auto binders = extract_constructor_binders(env, cty, ind, motive, {}, x, gen_ih);
            const auto renamed = fix_ih_binder_types(binders, rename_binders(binders, unames[c]));
            std::size_t ihs = 0;
            for (const auto& [bn, bt] : binders)
                if (is(bt, Node::K::App) && deep_equal(bt->a, motive)) ++ihs;
            const std::size_t nargs = binders.size() - ihs;
            std::vector<T> cargs = params;
            if (options().original_desugaring) {
                for (std::size_t i = 0; i < std::min(nargs, renamed.size()); ++i) cargs.push_back(var(renamed[i].first));
            } else {
                // the constructor's arguments: the binders that are not hypotheses (they interleave)
                for (std::size_t i = 0; i < std::min(binders.size(), renamed.size()); ++i)
                    if (!(is(binders[i].second, Node::K::App) && deep_equal(binders[i].second->a, motive))) cargs.push_back(var(renamed[i].first));
            }
            const T cterm = constr(con.index, ind, cargs);
            std::vector<std::pair<std::string, T>> items = renamed;
            const auto old_items = ctx.items();
            items.insert(items.end(), old_items.begin(), old_items.end());
            if (options().original_desugaring) {
                for (auto& [n, ty] : items) ty = subst(x, cterm, ty);
            } else {
                // (the original also substitutes in the new binders: when one is named as x, its
                // induction hypothesis P x becomes P (C … x), the goal itself -- unsound)
                for (std::size_t i = renamed.size(); i < items.size(); ++i) items[i].second = subst(x, cterm, items[i].second);
            }
            news.emplace_back(Ctx::from(items), subst(x, cterm, current));
        }
        const std::size_t n_constrs = ind->constrs.size();
        std::vector<Goal> gs = news;
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, [old, n_constrs, ind, unames, env, params, motive, x](std::vector<T> holes) {
            const std::size_t cut = std::min(n_constrs, holes.size());
            std::vector<T> proofs(holes.begin(), holes.begin() + static_cast<long>(cut)), rem(holes.begin() + static_cast<long>(cut), holes.end());
            std::vector<T> cases;
            const std::size_t m = std::min({ind->constrs.size(), unames.size(), proofs.size()});
            for (std::size_t c = 0; c < m; ++c) {
                const T cty = cty_with_params(env, ind->constrs[c].type, ind, params);
                const auto binders = extract_constructor_binders(env, cty, ind, motive, {}, x, true);
                const auto renamed = fix_ih_binder_types(binders, rename_binders(binders, unames[c]));
                T acc = proofs[c];
                for (auto it = renamed.rbegin(); it != renamed.rend(); ++it) acc = lam(it->first, it->second, acc);
                cases.push_back(acc);
            }
            rem.insert(rem.begin(), ind_elim(ind, motive, cases, var(x)));
            return old(rem);
        }));
    }
    if (k == "exists") {
        const T n = normalize(env, current);
        if (!(is(n, Node::K::App) && is(n->a, Node::K::App) && is(n->a->a, Node::K::Var) && (n->a->a->name == "ex" || n->a->a->name == "Exists")))
            return fail(ps, ":not_an_exists");
        const T ty = n->a->b, motive = n->b;
        auto pe = parse_and_eval(tac.arg, with_goal_ctx(env, ctx));
        if (auto* e = std::get_if<std::string>(&pe)) return fail(ps, *e);
        const T witness = std::get<T>(pe);
        std::vector<Goal> gs{{ctx, normalize(env, app(motive, witness))}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, [old, ty, motive, witness](std::vector<T> h) {
            if (h.empty()) throw Crash("no function clause matching in the exists reconstructor");
            h[0] = app(app(app(app(var("ex_intro"), ty), motive), witness), h[0]);
            return old(h);
        }));
    }
    if (k == "rewrite") {
        const std::string h = tac.arg;
        auto fv = find_variable(ps, h);
        if (!fv) return fail(ps, "{:variable_not_found, " + q(h) + "}");
        auto u = unwrap_eq_from_pi_raw(env, fv->second);
        if (!u) return fail(ps, ":not_an_equality");
        auto& [l_raw, r_raw, pi_args, ne] = *u;
        T l = tac.backward ? r_raw : l_raw, r = tac.backward ? l_raw : r_raw;
        for (const auto& [kk, v] : tac.with) {
            auto pe = parse_and_eval(v, with_goal_ctx(env, ctx));
            if (auto* t = std::get_if<T>(&pe)) {
                l = subst(kk, *t, l);
                r = subst(kk, *t, r);
            }
        }
        std::vector<std::string> pi_names;
        for (const auto& [n, d] : pi_args) pi_names.push_back(n);
        const T n_current = normalize(env, current);
        if (!options().original_desugaring) {
            // as Matita and Coq: the first instance of the side rewritten, all its occurrences
            // replaced, and the proof by Leibniz's principle eq_ind (no placeholder).  The
            // bindings of `with (x := e, …)` are simultaneous.
            Bindings given;
            for (const auto& [kk, v] : tac.with) {
                auto pe = parse_and_eval(v, with_goal_ctx(env, ctx));
                if (auto* t = std::get_if<T>(&pe)) given[kk] = *t;
            }
            // the lemma's other variables renamed apart (the values given may mention the goal's
            // variables of the same names)
            const std::vector<std::string> all_names = pi_names;
            Bindings ren = given;
            std::map<std::string, std::string> fresh_of;
            for (const auto& n : all_names)
                if (!given.contains(n)) {
                    fresh_of[n] = n + "'?";
                    ren[n] = var(fresh_of[n]);
                }
            l = subst_simultaneous(ren, tac.backward ? r_raw : l_raw);
            r = subst_simultaneous(ren, tac.backward ? l_raw : r_raw);
            pi_names.clear();
            for (const auto& n : all_names)
                if (fresh_of.contains(n)) pi_names.push_back(fresh_of[n]);
            // the goal as it is (Matita, Coq: no reduction first), else its normal form
            auto attempt = [&](const T& goal) -> std::optional<TacticResult> {
                // the goal's leading binders (∀ m, …): the rewriting happens under them
                std::vector<std::pair<std::string, T>> binders;
                T body = goal;
                Env benv = env;
                while (is(body, Node::K::Pi)) {
                    binders.emplace_back(body->name, body->a);
                    benv = benv.with_ctx(body->name, body->a);
                    body = body->b;
                }
                std::optional<Bindings> inst;
                if (pi_names.empty()) inst = Bindings{};
                else {
                    std::function<void(const T&)> search = [&](const T& t) {
                        if (inst || !t) return;
                        if (auto b = try_match(env, t, normalize(env, l), pi_names)) {
                            bool all = true;
                            for (const auto& n : pi_names) all = all && b->contains(n) && b->at(n);
                            if (all) {
                                inst = b;
                                return;
                            }
                        }
                        search(t->a);
                        search(t->b);
                        for (const auto& a : t->args) search(a);
                    };
                    search(body);
                }
                if (!inst) return std::nullopt;
                const T from = subst_simultaneous(*inst, l), to = subst_simultaneous(*inst, r);
                const T body2 = replace_expression(body, from, to, benv, {});
                T goal2 = body2;
                for (auto it = binders.rbegin(); it != binders.rend(); ++it) goal2 = pi(it->first, it->second, goal2);
                if (structural_equal(env, goal, goal2)) return std::nullopt;
                const std::string z = "z'";
                const T motive = lam(z, var("Any"), replace_expression(body, from, var(z), benv, {}));
                // the hypothesis, instantiated: h : l = r (forward: from = l, to = r)
                T h = fv->first;
                for (const auto& n : all_names) h = app(h, given.contains(n) ? given.at(n) : inst->at(fresh_of.at(n)));
                const bool forward = !tac.backward;
                std::vector<Goal> gs{{ctx, goal2}};
                gs.insert(gs.end(), rest.begin(), rest.end());
                return std::optional<TacticResult>(good(with_goals(gs, [old, motive, from, to, h, forward, binders](std::vector<T> holes) {
                    if (holes.empty()) throw Crash("no function clause matching in the rewrite reconstructor");
                    auto eq_ind = [](const T& x, const T& P, const T& px, const T& y, const T& e) {
                        return app(app(app(app(app(app(var("eq_ind"), var("Any")), x), P), px), y), e);
                    };
                    // a proof of to = from: h itself (backward), or its symmetric (forward)
                    const T e = forward ? eq_ind(from, lam("z'", var("Any"), app(app(app(var("eq"), var("Any")), var("z'")), from)),
                                                 app(app(var("eq_refl"), var("Any")), from), to, h)
                                        : h;
                    // under the goal's leading binders: λ xs. eq_ind … (p xs) … (rewriting under ∀)
                    T p = holes[0];
                    for (const auto& [x, d] : binders) p = app(p, var(x));
                    T proof = eq_ind(to, motive, p, from, e);
                    for (auto it = binders.rbegin(); it != binders.rend(); ++it) proof = lam(it->first, it->second, proof);
                    holes[0] = proof;
                    return old(holes);
                })));
        
            };
            if (auto r1 = attempt(current)) return *r1;
            if (auto r2 = attempt(n_current)) return *r2;
            return fail(ps, ":nothing_to_rewrite");
        }
        const T new_goal = replace_expression(n_current, l, r, env, pi_names);
        if (structural_equal(env, n_current, new_goal)) return fail(ps, ":nothing_to_rewrite");
        std::vector<Goal> gs{{ctx, new_goal}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        const T lb = l;
        return good(with_goals(gs, [old, h, lb](std::vector<T> holes) {
            if (holes.empty()) throw Crash("no function clause matching in the rewrite reconstructor");
            holes[0] = app(app(var("rewrite_" + h), lb), holes[0]);
            return old(holes);
        }));
    }
    if (k == "intuition") {
        // (no proof search: with the corrected desugaring, which the kernel checks, refused)
        if (!options().original_desugaring) return fail(ps, "{:no_proof_term, :intuition}");
        return solve_goal(ps, var("intuition_placeholder"));
    }
    if (k == "discriminate") {
        if (tac.has_arg) {
            Tac i;
            i.kind = "inversion";
            i.arg = tac.arg;
            return apply_parsed(ps, i);
        }
        const T n = normalize(env, current);
        auto lr = n ? unwrap_eq_t(n) : std::nullopt;
        if (!lr) return fail(ps, ":not_an_equation");
        if (options().original_desugaring) {
            if (impossible_eq(env, lr->first, lr->second)) return solve_goal(ps, app(app(var("eq_refl"), var("nat")), var("Zero")));
            return fail(ps, ":not_a_contradiction");
        }
        // (the original proved an impossible equation goal with eq_refl nat Zero; as Coq's, it is
        // a hypothesis that discriminate refutes)
        return fail(ps, ":discriminate_needs_a_hypothesis");
    }
    if (k == "inversion") {
        auto fv = find_variable(ps, tac.arg);
        if (!fv) return fail(ps, "{:variable_not_found, " + q(tac.arg) + "}");
        Tac d;
        d.kind = "destruct";
        d.arg = tac.arg;
        auto u = unwrap_eq_from_pi_raw(env, fv->second);
        if (u && impossible_eq(env, std::get<0>(*u), std::get<1>(*u))) {
            if (options().original_desugaring) return solve_goal(ps, var("inversion_refl"));  // (the original's: no proof)
            if (auto p = discrimination(env, fv->first, fv->second, current)) return solve_goal(ps, *p);
            return fail(ps, "{:cannot_discriminate, " + q(tac.arg) + "}");
        }
        return apply_parsed(ps, d);
    }
    if (k == "assert") {
        auto pe = parse_and_eval(tac.type, with_goal_ctx(env, ctx));
        if (auto* e = std::get_if<std::string>(&pe)) return fail(ps, *e);
        const T type = std::get<T>(pe);
        const std::string name = tac.arg;
        std::vector<Goal> gs{{ctx, type}, {ctx.push(name, type), current}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, [old, name, type](std::vector<T> h) {
            if (h.size() < 2) throw Crash("no function clause matching in the assert reconstructor");
            const T lt = app(lam(name, type, h[1]), h[0]);
            std::vector<T> r{lt};
            r.insert(r.end(), h.begin() + 2, h.end());
            return old(r);
        }));
    }
    if (k == "assumption") {
        if (const auto* c = ctx.find_if([&](const std::string&, const T& ty) { return equal(env, ty, current); })) return solve_goal(ps, var(c->name));
        return fail(ps, ":no_assumption_found");
    }
    if (k == "change" || (k == "unfold" && !options().original_desugaring)) {
        T target;
        if (k == "change") {
            auto pe = parse_and_eval(tac.arg, with_goal_ctx(env, ctx));
            if (auto* e = std::get_if<std::string>(&pe)) return fail(ps, *e);
            target = std::get<T>(pe);
            if (!equal(with_goal_ctx(env, ctx), target, current)) return fail(ps, "{:not_convertible, " + to_string(target) + ", " + to_string(current) + "}");
        } else {
            // unfold c: c replaced by its definition, the redexes it makes reduced
            auto fv = find_variable(ps, tac.arg);
            if (!fv || is_var(fv->first, tac.arg)) return fail(ps, "{:not_a_definition, " + q(tac.arg) + "}");
            std::function<T(const T&)> beta = [&](const T& t) -> T {
                if (!t) return t;
                switch (t->k) {
                    case Node::K::App: {
                        const T f = beta(t->a), a = beta(t->b);
                        if (is(f, Node::K::Lam)) return beta(subst(f->name, a, f->b));
                        return app(f, a);
                    }
                    case Node::K::Pi: return pi(t->name, beta(t->a), beta(t->b));
                    case Node::K::Lam: return lam(t->name, beta(t->a), beta(t->b));
                    default: return t;
                }
            };
            std::function<T(const T&)> unfold = [&](const T& t) -> T {
                if (!t) return t;
                switch (t->k) {
                    case Node::K::Var: return names_match(t->name, tac.arg) ? fv->first : t;
                    case Node::K::App: return app(unfold(t->a), unfold(t->b));
                    case Node::K::Pi: return pi(t->name, unfold(t->a), t->name == tac.arg ? t->b : unfold(t->b));
                    case Node::K::Lam: return lam(t->name, unfold(t->a), t->name == tac.arg ? t->b : unfold(t->b));
                    default: return t;
                }
            };
            target = beta(unfold(current));
        }
        std::vector<Goal> gs{{ctx, target}};
        gs.insert(gs.end(), rest.begin(), rest.end());
        return good(with_goals(gs, old));
    }
    if (k == "left") return choose_constructor(ps, 0, ":not_a_disjunction");
    if (k == "right") return choose_constructor(ps, 1, ":not_a_disjunction");
    return fail(ps, ":unknown_tactic");
}

}  // namespace

ProofState start_proof(const std::string& name, const T& target, const Env& env) {
    ProofState ps;
    ps.name = name;
    ps.target = target;
    ps.env = env;
    ps.goals = {{Ctx{}, target}};
    ps.reconstructor = [](std::vector<T> h) { return rec_one(h); };
    return ps;
}

TacticResult apply_tactic(const ProofState& ps, const std::string& tactic) {
    const Tac t = parse_tactic(tactic);
    if (t.kind == "unknown") return fail(ps, ":unknown_tactic");
    return apply_parsed(ps, t);
}

TacticResult apply_to_all_goals(const ProofState& ps, const std::string& tactic0) {
    std::string tactic = trim(tactic0);
    if (starts(tactic, "{") && ends(tactic, "}")) tactic = trim(tactic.substr(1, tactic.size() - 2));
    static const std::regex semi(R"(;\s*)");
    std::vector<std::string> parts;
    for (std::sregex_token_iterator it(tactic.begin(), tactic.end(), semi, -1), e; it != e; ++it)
        if (!it->str().empty()) parts.push_back(*it);
    if (parts.size() <= 1) return apply_tactic(ps, parts.empty() ? tactic : parts[0]);
    auto first = apply_tactic(ps, parts[0]);
    if (!first.ok) return first;
    const ProofState nps = first.ps;
    const std::size_t n_new = nps.goals.size() + 1 - ps.goals.size();
    std::vector<Goal> subgoals(nps.goals.begin(), nps.goals.begin() + static_cast<long>(n_new)), others(nps.goals.begin() + static_cast<long>(n_new), nps.goals.end());
    std::vector<ProofState> results;
    for (const auto& g : subgoals) {
        ProofState sub = nps;
        sub.goals = {g};
        sub.proof_term = nullptr;
        sub.reconstructor = [](std::vector<T> h) { return rec_one(h); };
        for (std::size_t i = 1; i < parts.size(); ++i) {
            auto r = apply_tactic(sub, parts[i]);
            if (!r.ok) return r;
            sub = r.ps;
        }
        results.push_back(sub);
    }
    std::vector<Goal> remaining;
    std::vector<std::pair<std::size_t, Rec>> subs;
    for (const auto& r : results) {
        remaining.insert(remaining.end(), r.goals.begin(), r.goals.end());
        subs.emplace_back(r.goals.size(), r.reconstructor);
    }
    const std::size_t n_rem = remaining.size();
    const Rec old = nps.reconstructor;
    ProofState out = nps;
    out.goals = remaining;
    out.goals.insert(out.goals.end(), others.begin(), others.end());
    out.reconstructor = [old, subs, n_rem](std::vector<T> all) {
        const std::size_t cut = std::min(n_rem, all.size());
        std::vector<T> sub_h(all.begin(), all.begin() + static_cast<long>(cut)), others_h(all.begin() + static_cast<long>(cut), all.end());
        std::vector<T> proofs;
        std::size_t at = 0;
        for (const auto& [n, rec] : subs) {
            const std::size_t e = std::min(at + n, sub_h.size());
            proofs.push_back(rec(std::vector<T>(sub_h.begin() + static_cast<long>(at), sub_h.begin() + static_cast<long>(e))));
            at = e;
        }
        proofs.insert(proofs.end(), others_h.begin(), others_h.end());
        return old(proofs);
    };
    if (out.goals.empty()) out.proof_term = out.reconstructor({});
    return good(out);
}

Solved solve_with_tactics(const std::string& name, const T& target, const std::vector<std::string>& tactics, const Env& env, std::string& out) {
    ProofState ps = start_proof(name, target, env);
    for (const auto& t : tactics) {
        if (t.empty()) continue;
        auto r = apply_to_all_goals(ps, t);
        if (!r.ok) {
            out += "Tactic error in " + name + " at '" + t + "': " + r.error + "\n";
            return Solved{false, nullptr, r.error};
        }
        ps = r.ps;
    }
    // (a tactic that closes the last goal without solve_goal -- apply of a constructor with no
    // premises, say -- leaves the term to its reconstructor: built here, as it was not before)
    if (ps.goals.empty()) return Solved{true, ps.proof_term || options().original_desugaring ? ps.proof_term : ps.reconstructor({}), {}};
    out += "Proof failed for " + name + ". Remaining goals:\n";
    for (const auto& [c, g] : ps.goals) {
        std::string names;
        for (const auto& [n, ty] : c.items()) names += (names.empty() ? "" : ", ") + q(n);
        out += to_string(g) + " in context [" + names + "]\n";
    }
    return Solved{false, nullptr, "{:unsolved_goals, …}"};
}

}  // namespace christine
