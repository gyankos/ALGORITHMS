// formallogic -- Java collection semantics the ontology alignment depends on.
// GNU GPL v3 or later (see COPYING).
//
// The original simple-ontology-alignment (Java) breaks ties and numbers the
// vertices of its flow network in the iteration order of java.util.HashMap /
// HashSet, and sums with DoubleStream.sum (compensated summation).  To be a
// faithful port -- same alignments, same costs -- these are emulated:
//
//  * String.hashCode over UTF-16 code units, Pair.hashCode = h(l) ^ h(r),
//    List.hashCode, Integer.hashCode;
//  * HashMap iteration order: buckets (h ^ h >>> 16) & (capacity - 1) in
//    increasing order, insertion order within a bucket; the capacity starts at
//    16 and doubles when size > 0.75·capacity; `copy_of` follows
//    new HashMap<>(Map) (capacity tableSizeFor(⌈n/0.75⌉)), `JSet::of` follows
//    new HashSet<>(Collection) (capacity tableSizeFor(⌈max(n,12)/0.75⌉)).
//    These are the JDK 21 rules, measured on the JDK (tests/onto/java_probe).
//    Buckets are never treeified here (Java treeifies chains of ≥ 8 in tables of
//    ≥ 64 entries, which only changes the order of such long chains);
//  * Double.compare, DoubleStream.sum.
#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace onto::java {

/// UTF-8 → UTF-16 code units (invalid bytes are taken as Latin-1).
std::u16string utf16(const std::string& s);
/// java.lang.String.hashCode()
std::int32_t hash(const std::string& s);
inline std::int32_t hash(std::int32_t i) { return i; }
inline std::int32_t hash(const std::pair<std::string, std::string>& p) { return hash(p.first) ^ hash(p.second); }
/// java.util.List<Integer>.hashCode()
std::int32_t hash(const std::vector<std::int32_t>& l);
inline std::int32_t hash(const std::pair<std::int32_t, std::vector<std::int32_t>>& p) { return hash(p.first) ^ hash(p.second); }

/// HashMap.tableSizeFor
std::size_t table_size_for(std::int64_t cap);

/// Double.compare
int compare(double a, double b);

/// DoubleStream.sum() (Kahan summation as in java.util.stream.Collectors).
class Sum {
public:
    void add(double v) {
        const double tmp = v - c_;
        const double velvel = s_ + tmp;
        c_ = (velvel - s_) - tmp;
        s_ = velvel;
        simple_ += v;
    }
    double value() const {
        const double tmp = s_ - c_;
        if (std::isnan(tmp) && std::isinf(simple_)) return simple_;
        return tmp;
    }

private:
    double s_ = 0, c_ = 0, simple_ = 0;
};

/// A sum independent of the order of the terms: compensated summation of the
/// terms sorted (the corrected alignment); `java_compat`: DoubleStream.sum in
/// the given order.
inline double total(std::vector<double> v, bool java_compat) {
    if (!java_compat) std::sort(v.begin(), v.end(), [](double a, double b) { return compare(a, b) < 0; });
    Sum s;
    for (double x : v) s.add(x);
    return s.value();
}

/// (int) of a double, as Java casts it.
std::int32_t to_int(double d);

/// A map with the iteration order of java.util.HashMap.
template <class K, class V>
class JMap {
public:
    JMap() = default;

    /// A map iterated in key order instead of Java's order (the corrected alignment).
    static JMap sorted_by_key() {
        JMap r;
        r.sorted_ = true;
        return r;
    }
    bool sorted() const noexcept { return sorted_; }

    /// new HashMap<>(m) (keeps m's ordering discipline)
    static JMap copy_of(const JMap& m) {
        JMap r;
        r.sorted_ = m.sorted_;
        if (!m.empty())  // JDK 21: tableSizeFor(ceil(n / 0.75)) -- measured, see tests
            r.cap_ = table_size_for(static_cast<std::int64_t>(std::ceil(static_cast<double>(m.size()) / 0.75)));
        for (const auto& [k, v] : m.entries()) r.put(k, v);
        return r;
    }
    /// new HashMap<>(initialCapacity)
    static JMap with_capacity(std::int64_t initial) {
        JMap r;
        r.cap_ = table_size_for(initial);
        return r;
    }

    std::size_t size() const noexcept { return items_.size(); }
    bool empty() const noexcept { return items_.empty(); }
    bool contains(const K& k) const { return find_index(k).has_value(); }

    V* get(const K& k) {
        auto i = find_index(k);
        return i ? &items_[*i].second : nullptr;
    }
    const V* get(const K& k) const {
        auto i = find_index(k);
        return i ? &items_[*i].second : nullptr;
    }
    V& at(const K& k) {
        if (V* v = get(k)) return *v;
        throw std::out_of_range("JMap::at");
    }
    const V& at(const K& k) const {
        if (const V* v = get(k)) return *v;
        throw std::out_of_range("JMap::at");
    }

    /// put: a new key goes at the end of its bucket; an old one keeps its place.
    void put(const K& k, V v) {
        if (auto i = find_index(k)) {
            items_[*i].second = std::move(v);
            return;
        }
        items_.emplace_back(k, std::move(v));
        while (static_cast<double>(items_.size()) > 0.75 * static_cast<double>(cap_)) cap_ *= 2;
    }
    bool erase(const K& k) {
        auto i = find_index(k);
        if (!i) return false;
        items_.erase(items_.begin() + static_cast<std::ptrdiff_t>(*i));
        return true;
    }

    /// Entries in Java's iteration order.
    std::vector<std::pair<K, V>> entries() const {
        std::vector<std::size_t> idx(items_.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        if (sorted_)
            std::sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b) { return items_[a].first < items_[b].first; });
        else
            std::stable_sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b) {
                return bucket(items_[a].first) < bucket(items_[b].first);
            });
        std::vector<std::pair<K, V>> out;
        out.reserve(idx.size());
        for (std::size_t i : idx) out.push_back(items_[i]);
        return out;
    }
    std::vector<K> keys() const {
        std::vector<K> out;
        for (auto& [k, v] : entries()) out.push_back(k);
        return out;
    }
    std::vector<V> values() const {
        std::vector<V> out;
        for (auto& [k, v] : entries()) out.push_back(v);
        return out;
    }
    /// replaceAll: same keys, same places.
    template <class F>
    void replace_all(F f) {
        for (auto& [k, v] : items_) v = f(k, v);
    }
    std::size_t capacity() const noexcept { return cap_; }

private:
    std::size_t bucket(const K& k) const {
        const auto h = static_cast<std::uint32_t>(hash(k));
        return (h ^ (h >> 16)) & (cap_ - 1);
    }
    std::optional<std::size_t> find_index(const K& k) const {
        for (std::size_t i = 0; i < items_.size(); ++i)
            if (items_[i].first == k) return i;
        return std::nullopt;
    }

    std::vector<std::pair<K, V>> items_;  ///< insertion order
    std::size_t cap_ = 16;
    bool sorted_ = false;
};

/// A set with the iteration order of java.util.HashSet.
template <class K>
class JSet {
public:
    JSet() = default;
    /// new HashSet<>(c), c given in its iteration order; with `sorted`, a set
    /// iterated in key order instead (the corrected alignment)
    static JSet of(const std::vector<K>& c, bool sorted = false) {
        JSet s;
        if (sorted) {
            s.m_ = JMap<K, char>::sorted_by_key();
            for (const K& k : c) s.add(k);
            return s;
        }
        // JDK 21: HashMap.newHashMap(max(n, 12)), i.e. tableSizeFor(ceil(max(n, 12) / 0.75))
        const double n = static_cast<double>(std::max<std::size_t>(c.size(), 12));
        s.m_ = JMap<K, char>::with_capacity(static_cast<std::int64_t>(std::ceil(n / 0.75)));
        for (const K& k : c) s.add(k);
        return s;
    }
    bool add(const K& k) {
        if (m_.contains(k)) return false;
        m_.put(k, 0);
        return true;
    }
    bool remove(const K& k) { return m_.erase(k); }
    bool contains(const K& k) const { return m_.contains(k); }
    std::size_t size() const noexcept { return m_.size(); }
    bool empty() const noexcept { return m_.empty(); }
    std::vector<K> items() const { return m_.keys(); }
    void retain_all(const std::function<bool(const K&)>& keep) {
        for (const K& k : m_.keys())
            if (!keep(k)) m_.erase(k);
    }

private:
    JMap<K, char> m_;
};

}  // namespace onto::java
