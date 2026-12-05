// formallogic -- equality and hashing derived from a type's members, by C++26 static reflection
// (P2996) and annotations (P3394), so that no type hand-writes them member by member.
//
//   struct Expr { …; [[=fl::skip]] int line = 0; };          // not part of the value
//   bool operator==(const Expr& a, const Expr& b) { return fl::equal(a, b); }
//   std::size_t hash(const Expr& e) noexcept { return fl::hash(e); }
//
// fl::equal (after Lemire's deep_equal, lemire.me/blog, 2025-11-09): a type with its own == uses
// it; a range compares sizes, then elements in order; a pointer-like type its pointees (two nulls
// equal); any other class each non-static data member (bases included), private ones too, but
// those annotated [[=fl::skip]].
// fl::hash (after "Hashing in C++26", blog.infotraining.pl): a type with a hash() member, or a
// std::hash specialisation, uses it; arithmetic and enumeration types their value; optional,
// variant and ranges their contents; any other class combines its sub-objects, but those
// annotated [[=fl::skip]].  Equal values hash alike when every type involved keeps its own
// == and hash consistent.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <functional>
#include <iterator>
#include <memory>
#include <meta>
#include <optional>
#include <ranges>
#include <type_traits>
#include <variant>

namespace fl {

/// Annotation: a member that is not part of the value (a source position, a cache, how it was
/// written): [[=fl::skip]].
struct Skip {};
inline constexpr Skip skip{};

namespace detail {

consteval bool skipped(std::meta::info m) {
    for (auto a : std::meta::annotations_of(m))
        if (std::meta::remove_cvref(std::meta::type_of(a)) == ^^Skip) return true;
    return false;
}

template <class T>
consteval auto members() {
    constexpr auto ctx = std::meta::access_context::unchecked();
    return std::define_static_array(std::meta::nonstatic_data_members_of(^^T, ctx));
}

template <class T>
consteval auto bases() {
    constexpr auto ctx = std::meta::access_context::unchecked();
    return std::define_static_array(std::meta::bases_of(^^T, ctx));
}

template <class T>
concept has_eq = requires(const T& a, const T& b) {
    { a == b } -> std::convertible_to<bool>;
};
template <class T>
concept pointer_like = requires(const T& p) {
    *p;
    static_cast<bool>(p);
} && !std::ranges::range<T>;
template <class T>
concept has_hash_member = requires(const T& t) {
    { t.hash() } -> std::convertible_to<std::size_t>;
};
template <class T>
concept has_std_hash = requires(const T& t) {
    { std::hash<T>{}(t) } -> std::convertible_to<std::size_t>;
};

constexpr std::size_t mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}

template <class>
inline constexpr bool is_optional = false;
template <class T>
inline constexpr bool is_optional<std::optional<T>> = true;
template <class>
inline constexpr bool is_variant = false;
template <class... T>
inline constexpr bool is_variant<std::variant<T...>> = true;

}  // namespace detail

template <class T>
bool equal(const T& a, const T& b);

/// The members' equality (for a class's operator==; never calls the class's own ==).
template <class T>
    requires std::is_class_v<T>
bool equal_members(const T& a, const T& b) {
    template for (constexpr auto base : detail::bases<T>()) {
        using B = typename[:std::meta::type_of(base):];
        if (!equal(static_cast<const B&>(a), static_cast<const B&>(b))) return false;
    }
    template for (constexpr auto m : detail::members<T>()) {
        if constexpr (!detail::skipped(m))
            if (!equal(a.[:m:], b.[:m:])) return false;
    }
    return true;
}

template <class T>
bool equal(const T& a, const T& b) {
    if constexpr (detail::has_eq<T>) {
        return a == b;
    } else if constexpr (std::ranges::range<T>) {
        auto i = std::ranges::begin(a), j = std::ranges::begin(b);
        const auto ie = std::ranges::end(a), je = std::ranges::end(b);
        for (; i != ie && j != je; ++i, ++j)
            if (!equal(*i, *j)) return false;
        return i == ie && j == je;
    } else if constexpr (detail::pointer_like<T>) {
        if (!a || !b) return !a && !b;
        return equal(*a, *b);
    } else {
        static_assert(std::is_class_v<T>, "fl::equal: no ==, not a range, a pointer or a class");
        return equal_members(a, b);
    }
}

template <class T>
std::size_t hash(const T& t) noexcept;

/// The members' hash (for a class's hash(); never calls the class's own hash).
template <class T>
    requires std::is_class_v<T>
std::size_t hash_members(const T& t) noexcept {
    std::size_t h = 0x51ed2701;
    template for (constexpr auto base : detail::bases<T>()) {
        using B = typename[:std::meta::type_of(base):];
        h = detail::mix(h, hash(static_cast<const B&>(t)));
    }
    template for (constexpr auto m : detail::members<T>()) {
        if constexpr (!detail::skipped(m)) h = detail::mix(h, hash(t.[:m:]));
    }
    return h;
}

template <class T>
std::size_t hash(const T& t) noexcept {
    if constexpr (detail::has_hash_member<T>) {
        return t.hash();
    } else if constexpr (std::is_enum_v<T>) {
        return std::hash<std::underlying_type_t<T>>{}(static_cast<std::underlying_type_t<T>>(t));
    } else if constexpr (detail::has_std_hash<T>) {
        return std::hash<T>{}(t);
    } else if constexpr (detail::is_optional<T>) {
        return t ? detail::mix(0x0b7, hash(*t)) : 0x0b6;
    } else if constexpr (detail::is_variant<T>) {
        return std::visit([&](const auto& v) noexcept { return detail::mix(t.index(), hash(v)); }, t);
    } else if constexpr (std::ranges::range<T>) {
        std::size_t h = 0x9e3779b9, n = 0;
        for (const auto& x : t) {
            h = detail::mix(h, hash(x));
            ++n;
        }
        return detail::mix(h, n);
    } else if constexpr (std::is_class_v<T>) {
        return hash_members(t);
    } else {
        static_assert(!sizeof(T), "fl::hash: no hash for this type");
    }
}

/// For unordered containers: std::unordered_map<K, V, fl::Hash>.
struct Hash {
    template <class T>
    std::size_t operator()(const T& t) const noexcept {
        return hash(t);
    }
};

}  // namespace fl
