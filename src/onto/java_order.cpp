// formallogic -- Java collection semantics for the ontology alignment.
// GNU GPL v3 or later (see COPYING).
#include "onto/java_order.hpp"

#include <limits>

namespace onto::java {

std::u16string utf16(const std::string& s) {
    std::u16string out;
    for (std::size_t i = 0; i < s.size();) {
        const auto c = static_cast<unsigned char>(s[i]);
        std::uint32_t cp = c;
        std::size_t len = 1;
        if (c >= 0xF0 && i + 3 < s.size()) {
            cp = ((c & 0x07u) << 18) | ((static_cast<unsigned char>(s[i + 1]) & 0x3Fu) << 12) |
                 ((static_cast<unsigned char>(s[i + 2]) & 0x3Fu) << 6) | (static_cast<unsigned char>(s[i + 3]) & 0x3Fu);
            len = 4;
        } else if (c >= 0xE0 && i + 2 < s.size()) {
            cp = ((c & 0x0Fu) << 12) | ((static_cast<unsigned char>(s[i + 1]) & 0x3Fu) << 6) |
                 (static_cast<unsigned char>(s[i + 2]) & 0x3Fu);
            len = 3;
        } else if (c >= 0xC0 && i + 1 < s.size()) {
            cp = ((c & 0x1Fu) << 6) | (static_cast<unsigned char>(s[i + 1]) & 0x3Fu);
            len = 2;
        }
        if (cp >= 0x10000) {
            cp -= 0x10000;
            out.push_back(static_cast<char16_t>(0xD800 + (cp >> 10)));
            out.push_back(static_cast<char16_t>(0xDC00 + (cp & 0x3FF)));
        } else {
            out.push_back(static_cast<char16_t>(cp));
        }
        i += len;
    }
    return out;
}

std::int32_t hash(const std::string& s) {
    std::uint32_t h = 0;
    for (char16_t c : utf16(s)) h = 31u * h + static_cast<std::uint32_t>(c);
    return static_cast<std::int32_t>(h);
}

std::int32_t hash(const std::vector<std::int32_t>& l) {
    std::uint32_t h = 1;
    for (std::int32_t e : l) h = 31u * h + static_cast<std::uint32_t>(e);
    return static_cast<std::int32_t>(h);
}

std::size_t table_size_for(std::int64_t cap) {
    std::size_t n = 1;
    while (static_cast<std::int64_t>(n) < cap) n <<= 1;
    return n;
}

int compare(double a, double b) {
    if (a < b) return -1;
    if (a > b) return 1;
    // NaN is greater than everything (and equal to itself); -0.0 < 0.0
    const bool na = std::isnan(a), nb = std::isnan(b);
    if (na || nb) return na == nb ? 0 : (na ? 1 : -1);
    const bool sa = std::signbit(a), sb = std::signbit(b);
    return sa == sb ? 0 : (sa ? -1 : 1);
}

std::int32_t to_int(double d) {
    if (std::isnan(d)) return 0;
    if (d >= static_cast<double>(std::numeric_limits<std::int32_t>::max())) return std::numeric_limits<std::int32_t>::max();
    if (d <= static_cast<double>(std::numeric_limits<std::int32_t>::min())) return std::numeric_limits<std::int32_t>::min();
    return static_cast<std::int32_t>(d);  // truncation toward zero
}

}  // namespace onto::java
