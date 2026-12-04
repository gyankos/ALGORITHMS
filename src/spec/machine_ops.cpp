// formallogic -- the machine semantics of each operation (spec/machine_ops.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/machine_ops.hpp"

#include <set>
#include <string>
#include <utility>

#include "mdf/safe_math.hpp"

namespace spec::machine {

namespace {

/// The kind of a sub-expression: exact, int64, binary64, or a literal (an integer one, a decimal
/// one), which takes the kind of what it is combined with, as a C++ literal does.
enum class K { exact, int64, binary64, lit_int, lit_dec };

K join(K a, K b) {
    if (a == K::exact || b == K::exact) return K::exact;
    if (a == K::binary64 || b == K::binary64 || a == K::lit_dec || b == K::lit_dec) return K::binary64;
    return K::int64;
}

Expr call(const char* name, std::vector<Expr> args, int line) {
    Expr e;
    e.kind = Expr::Kind::apply;
    e.target.name = name;
    e.target.path = {name};
    e.kids = std::move(args);
    e.line = line;
    return e;
}

/// a literal that is exactly a binary64 (0.5, 3) needs no conversion
bool exact_double(const Rational& q) {
    const double d = mdf::nearest_double(q);
    const auto back = Rational::from_double(d);
    return back && *back == q;
}

const std::set<std::string>& int_preserving() {  // of integers, an integer (C++: the same type)
    static const std::set<std::string> s{"abs", "sign", "floor", "ceil", "round", "trunc", "min", "max", "idiv", "mod"};
    return s;
}
const std::set<std::string>& never_overflow() {  // within the range of their arguments
    static const std::set<std::string> s{"sign", "floor", "ceil", "round", "trunc", "min", "max", "mod"};
    return s;
}
const std::set<std::string>& exact_on_doubles() {  // of doubles, a double exactly (no rounding)
    static const std::set<std::string> s{"abs", "sign", "floor", "ceil", "round", "trunc", "min", "max"};
    return s;
}

bool is_mdf_fn(const std::string& n) {
    for (const mdf::Fn f : mdf::all_fns())
        if (n == mdf::fn_name(f)) return true;
    return false;
}

struct Typer {
    const KindOf& kind_of;

    Expr wrap(Expr x, K k) const {
        if (k == K::int64) return call("int64", {std::move(x)}, x.line);
        if (k == K::binary64) return call("binary64", {std::move(x)}, x.line);
        return x;
    }
    /// x (of kind k) as a binary64 operand: an INTEGER converted, a literal rounded
    Expr to_double(Expr x, K k) const {
        if (k == K::binary64 || k == K::exact) return x;
        if ((k == K::lit_int || k == K::lit_dec) && x.kind == Expr::Kind::number && exact_double(x.value)) return x;
        if ((k == K::lit_int || k == K::lit_dec) && x.kind == Expr::Kind::neg && x.kids[0].kind == Expr::Kind::number && exact_double(x.kids[0].value))
            return x;
        return call("binary64", {std::move(x)}, x.line);
    }

    std::pair<Expr, K> go(const Expr& e) const {
        switch (e.kind) {
            case Expr::Kind::number: return {e, e.decimal || !e.value.is_integer() ? K::lit_dec : K::lit_int};
            case Expr::Kind::target: {
                switch (kind_of(e.target)) {
                    case Kind::int64: return {e, K::int64};
                    case Kind::binary64: return {e, K::binary64};
                    default: return {e, K::exact};
                }
            }
            case Expr::Kind::neg: {
                auto [a, k] = go(e.kids[0]);
                Expr n = e;
                n.kids = {a};
                if (k == K::int64) return {wrap(n, K::int64), K::int64};  // -(-2^63) overflows
                return {n, k};  // exact; a double's negation is exact; a literal stays one
            }
            case Expr::Kind::binary: {
                auto [a, ka] = go(e.kids[0]);
                auto [b, kb] = go(e.kids[1]);
                const K k = join(ka, kb);
                Expr n = e;
                if (k == K::exact) {
                    n.kids = {a, b};
                    return {n, k};
                }
                if (k == K::int64) {
                    if (e.op == '/') return {wrap(call("quot", {a, b}, e.line), k), k};
                    n.kids = {a, b};
                    return {wrap(n, k), k};
                }
                n.kids = {to_double(a, ka), to_double(b, kb)};
                return {wrap(n, k), k};
            }
            case Expr::Kind::apply: {
                const std::string& f = e.target.name;
                if (e.ext || f == "old" || f == "new" || !is_mdf_fn(f)) {
                    // a Christine function, a structured value, a ghost: exact (its arguments are
                    // mapped at Christine's boundary, mdf::christine_value)
                    Expr n = e;
                    for (auto& k : n.kids) k = go(k).first;
                    return {n, K::exact};
                }
                std::vector<std::pair<Expr, K>> as;
                for (const auto& k : e.kids) as.push_back(go(k));
                Expr n = e;
                n.kids.clear();
                if (f == "int64" || f == "binary64") {  // written explicitly: a conversion
                    n.kids = {as[0].first};
                    return {n, f == "int64" ? K::int64 : K::binary64};
                }
                K k = K::int64;
                bool any_exact = false;
                for (const auto& [x, kx] : as) {
                    if (kx == K::exact) any_exact = true;
                    k = join(k, kx);
                }
                if (any_exact) {
                    for (auto& [x, kx] : as) n.kids.push_back(x);
                    return {n, K::exact};
                }
                if (f == "quot" && k == K::int64) {
                    for (auto& [x, kx] : as) n.kids.push_back(x);
                    return {wrap(n, K::int64), K::int64};
                }
                if (k == K::int64 && int_preserving().contains(f)) {
                    for (auto& [x, kx] : as) n.kids.push_back(x);
                    if (never_overflow().contains(f)) return {n, K::int64};
                    return {wrap(n, K::int64), K::int64};
                }
                // a double function (C++ converts an integer argument to double: std::sqrt(int))
                for (auto& [x, kx] : as) n.kids.push_back(to_double(x, kx));
                if (exact_on_doubles().contains(f)) return {n, K::binary64};
                if (f == "quot") n.target.name = n.target.path[0] = "div";  // quot of doubles: C++'s /
                return {wrap(n, K::binary64), K::binary64};
            }
        }
        return {e, K::exact};
    }

    Cond cond(const Cond& c) const {
        Cond n = c;
        switch (c.kind) {
            case Cond::Kind::compare: {
                auto [a, ka] = go(c.sides[0]);
                auto [b, kb] = go(c.sides[1]);
                const K k = join(ka, kb);
                if (k == K::binary64) {
                    a = to_double(a, ka);
                    b = to_double(b, kb);
                }
                n.sides = {a, b};
                return n;
            }
            case Cond::Kind::member: n.sides = {go(c.sides[0]).first}; return n;
            case Cond::Kind::negation:
            case Cond::Kind::conjunction:
            case Cond::Kind::disjunction:
                for (auto& k : n.kids) k = cond(k);
                return n;
            default: return n;
        }
    }
};

}  // namespace

Expr typed(const Expr& e, const KindOf& kind_of, std::optional<Kind> store) {
    Expr x = Typer{kind_of}.go(e).first;
    // the store converts to its register's kind: its conversion is that one
    if (store && x.kind == Expr::Kind::apply && !x.ext && x.kids.size() == 1 &&
        ((*store == Kind::int64 && x.target.name == "int64") || (*store == Kind::binary64 && x.target.name == "binary64")))
        return x.kids[0];
    return x;
}

Cond typed(const Cond& c, const KindOf& kind_of) { return Typer{kind_of}.cond(c); }

}  // namespace spec::machine
