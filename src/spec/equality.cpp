// formallogic -- structural equality and hashing of the specification's terms (Target, Expr,
// Cond, ActionSpec, Hml), for comparisons and keys: never by their text.
// GNU GPL v3 or later (see COPYING).
#include <functional>

#include "spec/spec.hpp"

namespace spec {

namespace {
std::size_t mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}
std::size_t hs(const std::string& s) noexcept { return std::hash<std::string>{}(s); }
template <class T>
std::size_t hv(std::size_t h, const std::vector<T>& v) noexcept {
    h = mix(h, v.size());
    for (const auto& x : v) h = mix(h, hash(x));
    return h;
}
std::size_t hb(const mdf::absint::Bound& b) noexcept {
    return mix(mix(static_cast<std::size_t>(b.kind), b.finite() ? b.value.hash() : 0), b.open);
}
}  // namespace

bool operator==(const Target& a, const Target& b) { return a.name == b.name && a.field == b.field && a.path == b.path; }

bool operator==(const Expr& a, const Expr& b) {
    if (a.kind != b.kind) return false;
    switch (a.kind) {
        case Expr::Kind::number: return a.value == b.value && a.decimal == b.decimal;
        case Expr::Kind::target: return a.target == b.target;
        case Expr::Kind::neg: return a.kids == b.kids;
        case Expr::Kind::binary: return a.op == b.op && a.kids == b.kids;
        case Expr::Kind::apply: return a.target == b.target && a.kids == b.kids;
    }
    return false;
}

bool operator==(const Cond& a, const Cond& b) {
    if (a.kind != b.kind) return false;
    switch (a.kind) {
        case Cond::Kind::tt:
        case Cond::Kind::ff: return true;
        case Cond::Kind::compare: return a.op == b.op && a.sides == b.sides;
        case Cond::Kind::member: return a.sides == b.sides && a.range == b.range;
        case Cond::Kind::negation:
        case Cond::Kind::conjunction:
        case Cond::Kind::disjunction: return a.kids == b.kids;
    }
    return false;
}

bool operator==(const ActionSpec& a, const ActionSpec& b) {
    return a.kind == b.kind && a.text == b.text && a.to == b.to && a.parts == b.parts;
}

bool operator==(const DeclareAct& a, const DeclareAct& b) { return a.action == b.action && a.where == b.where; }

bool operator==(const Hml& a, const Hml& b) {
    return a.kind == b.kind && a.any == b.any && a.complement == b.complement && a.name == b.name && a.count == b.count &&
           a.actions == b.actions && a.args == b.args && (a.kind != Hml::Kind::data || a.data == b.data) && a.kids == b.kids;
}

std::size_t hash(const Target& t) noexcept {
    std::size_t h = hs(t.name);
    if (t.field) h = mix(h, hs(*t.field));
    for (const auto& p : t.path) h = mix(h, hs(p));
    return h;
}

std::size_t hash(const Expr& e) noexcept {
    std::size_t h = static_cast<std::size_t>(e.kind) + 0x1000;
    switch (e.kind) {
        case Expr::Kind::number: return mix(mix(h, e.value.hash()), e.decimal);
        case Expr::Kind::target: return mix(h, hash(e.target));
        case Expr::Kind::neg: return hv(h, e.kids);
        case Expr::Kind::binary: return hv(mix(h, static_cast<unsigned char>(e.op)), e.kids);
        case Expr::Kind::apply: return hv(mix(h, hash(e.target)), e.kids);
    }
    return h;
}

std::size_t hash(const Cond& c) noexcept {
    std::size_t h = static_cast<std::size_t>(c.kind) + 0x2000;
    switch (c.kind) {
        case Cond::Kind::tt:
        case Cond::Kind::ff: return h;
        case Cond::Kind::compare: return hv(mix(h, hs(c.op)), c.sides);
        case Cond::Kind::member:
            // (empty intervals are equal whatever their bounds)
            if (c.range.is_empty()) return mix(hv(h, c.sides), 1);
            return mix(mix(hv(h, c.sides), hb(c.range.lo())), hb(c.range.hi()));
        default: return hv(h, c.kids);
    }
}

std::size_t hash(const ActionSpec& a) noexcept {
    return hv(mix(mix(static_cast<std::size_t>(a.kind) + 0x3000, hs(a.text)), hs(a.to)), a.parts);
}

namespace {
std::size_t hash_da(const DeclareAct& d) noexcept { return mix(hash(d.action), d.where ? hash(*d.where) : 0); }
}  // namespace

std::size_t hash(const Hml& x) noexcept {
    std::size_t h = mix(static_cast<std::size_t>(x.kind) + 0x4000, (x.any ? 1 : 0) | (x.complement ? 2 : 0));
    h = mix(h, hs(x.name));
    if (x.count) h = mix(h, *x.count + 1);
    h = hv(h, x.actions);
    for (const auto& d : x.args) h = mix(h, hash_da(d));
    if (x.kind == Hml::Kind::data) h = mix(h, hash(x.data));
    return hv(h, x.kids);
}

}  // namespace spec
