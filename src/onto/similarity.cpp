// formallogic -- string and vector similarities for ontology alignment.
// GNU GPL v3 or later (see COPYING).
#include "onto/similarity.hpp"

#include <cctype>
#include <cmath>
#include <cstdlib>
#include <cwctype>
#include <fstream>
#include <stdexcept>

#include <zlib.h>

namespace onto {

namespace {

std::u16string lower(const std::u16string& s) {
    std::u16string out = s;
    for (auto& c : out) c = static_cast<char16_t>(std::towlower(static_cast<wint_t>(c)));
    return out;
}

bool java_space(char16_t c) { return c == u' ' || c == u'\t' || c == u'\n' || c == 0x0B || c == u'\f' || c == u'\r'; }

/// String.split("\\s"): trailing empty strings removed, inner and leading kept.
std::vector<std::u16string> split_ws(const std::u16string& s) {
    std::vector<std::u16string> parts;
    std::u16string cur;
    bool matched = false;
    for (char16_t c : s) {
        if (java_space(c)) {
            parts.push_back(cur);
            cur.clear();
            matched = true;
        } else {
            cur.push_back(c);
        }
    }
    if (!matched) return {s};
    parts.push_back(cur);
    while (!parts.empty() && parts.back().empty()) parts.pop_back();
    return parts;
}

std::vector<std::u16string> word_letter_pairs(const std::u16string& s, bool java_compat) {
    std::vector<std::u16string> all;
    for (const auto& w : split_ws(s)) {
        if (w.empty()) {
            if (!java_compat) continue;
            throw std::invalid_argument("dice_bigram: empty word (NegativeArraySizeException in the original)");
        }
        for (std::size_t p = 0; p + 1 < w.size(); ++p) all.push_back(w.substr(p, 2));
    }
    return all;
}

}  // namespace

double dice_bigram(const std::string& a, const std::string& b, bool java_compat) {
    const std::u16string s1 = java::utf16(a), s2 = java::utf16(b);
    if (s1.empty() && s2.empty()) return 1;
    if (s1.empty() || s2.empty()) return 0;
    const auto pairs1 = word_letter_pairs(lower(s1), java_compat);
    auto pairs2 = word_letter_pairs(lower(s2), java_compat);
    int intersection = 0;
    const std::size_t uni = pairs1.size() + pairs2.size();
    for (const auto& p1 : pairs1)
        for (std::size_t k = 0; k < pairs2.size(); ++k)
            if (p1 == pairs2[k]) {
                ++intersection;
                pairs2.erase(pairs2.begin() + static_cast<std::ptrdiff_t>(k));
                break;
            }
    return (2.0 * intersection) / static_cast<double>(uni);  // 0/0 = NaN, as in Java
}

double kernel(const std::vector<float>& a, const std::vector<float>& b) {
    double sum = 0;
    const std::size_t n = std::min(a.size(), b.size());
    for (std::size_t i = 0; i < n; ++i) {
        const volatile float p = a[i] * b[i];  // a float product, as in Java
        sum += p;
    }
    return sum;
}

double kernel_n(const std::vector<float>& a, const std::vector<float>& b) {
    return kernel(a, b) / std::sqrt(kernel(a, a) * kernel(b, b));
}

double cosine(const Eigen::VectorXd& a, const Eigen::VectorXd& b) { return a.dot(b) / std::sqrt(a.squaredNorm() * b.squaredNorm()); }

// --------------------------------------------------------------------------- Numberbatch

Numberbatch::Numberbatch(const std::string& path, std::string language, double max_theta, Phrases phrases)
    : max_theta_(max_theta), language_(std::move(language)), phrases_(phrases) {
    gzFile f = gzopen(path.c_str(), "rb");  // reads plain files too
    if (!f) throw std::invalid_argument("cannot open " + path);
    std::string buf, cur;
    char chunk[1 << 16];
    bool header = true;
    int n;
    while ((n = gzread(f, chunk, sizeof chunk)) > 0) {
        for (int i = 0; i < n; ++i) {
            if (chunk[i] == '\n') {
                if (!header) line(cur);
                header = false;
                cur.clear();
            } else if (chunk[i] != '\r') {
                cur.push_back(chunk[i]);
            }
        }
    }
    if (!cur.empty() && !header) line(cur);
    gzclose(f);
}

void Numberbatch::line(const std::string& l) {
    // columns = line.split(" ")
    std::vector<std::string> cols;
    std::size_t b = 0;
    for (;;) {
        const auto e = l.find(' ', b);
        cols.push_back(l.substr(b, e == std::string::npos ? std::string::npos : e - b));
        if (e == std::string::npos) break;
        b = e + 1;
    }
    while (!cols.empty() && cols.back().empty()) cols.pop_back();
    if (cols.empty()) return;
    std::string word = cols[0], lang = "en";
    if (word.rfind("/c/", 0) == 0) {
        // the multilingual file (numberbatch-19.08.txt.gz): /c/<language>/<word>[/<pos>...]
        const auto l2 = word.find('/', 3);
        if (l2 == std::string::npos) return;
        lang = word.substr(3, l2 - 3);
        const auto w2 = word.find('/', l2 + 1);
        word = word.substr(l2 + 1, w2 == std::string::npos ? std::string::npos : w2 - l2 - 1);
    } else {
        // the English file (numberbatch-en-19.08.txt.gz), as the original reads it: /c/en/<word>
        const auto slash = word.find('/');
        if (slash != std::string::npos) word = word.substr(0, slash);
    }
    if (!language_.empty() && language_ != lang) return;
    for (auto& c : word)
        if (c == '_') c = ' ';
    std::vector<float> v;
    for (std::size_t i = 1; i < cols.size(); ++i) v.push_back(std::strtof(cols[i].c_str(), nullptr));
    vectors_[word] = std::move(v);
}

std::vector<std::string> Numberbatch::filter_by_max_val(const std::string& word) const {
    if (auto it = filter_cache_.find(word); it != filter_cache_.end()) return it->second;
    std::vector<std::string> out;
    for (const auto& [w, v] : vectors_)
        if (dice_bigram(w, word) >= max_theta_) out.push_back(w);
    filter_cache_.emplace(word, out);
    return out;
}

const std::vector<float>* Numberbatch::vector(const std::string& word) const {
    auto it = vectors_.find(word);
    return it == vectors_.end() ? nullptr : &it->second;
}

std::optional<Eigen::VectorXd> Numberbatch::phrase_vector(const std::string& name) const {
    std::vector<std::string> words;
    std::string cur;
    for (char ch : name) {
        if (std::isspace(static_cast<unsigned char>(ch)) || ch == '_') {
            if (!cur.empty()) words.push_back(cur);
            cur.clear();
        } else {
            cur.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(ch))));
        }
    }
    if (!cur.empty()) words.push_back(cur);
    std::optional<Eigen::VectorXd> sum;
    int n = 0;
    for (const auto& w : words) {
        const std::vector<float>* v = vector(w);
        if (!v) {
            // the closest entry by bigram similarity, if within max_theta (ties: the least entry)
            std::string best;
            double best_sim = -1;
            for (const auto& e : filter_by_max_val(w)) {
                const double d = dice_bigram(e, w);
                if (d > best_sim || (d == best_sim && e < best)) {
                    best_sim = d;
                    best = e;
                }
            }
            if (best_sim < 0) continue;
            v = vector(best);
        }
        Eigen::VectorXd x(static_cast<Eigen::Index>(v->size()));
        for (std::size_t i = 0; i < v->size(); ++i) x(static_cast<Eigen::Index>(i)) = (*v)[i];
        if (!sum) sum = Eigen::VectorXd::Zero(x.size());
        if (sum->size() != x.size()) continue;
        *sum += x;
        ++n;
    }
    if (!sum || n == 0) return std::nullopt;
    return *sum / n;
}

double Numberbatch::normalised_distance(const std::string& left, const std::string& right) {
    if (auto it = distance_cache_.find({left, right}); it != distance_cache_.end()) return it->second;
    double similarity = 0;
    const auto ys = filter_by_max_val(right);
    for (const auto& x : filter_by_max_val(left))
        for (const auto& y : ys) {
            const double s = kernel_n(vectors_.at(x), vectors_.at(y));
            if (s > similarity) similarity = s;
        }
    if (phrases_ == Phrases::average) {
        const auto pl = phrase_vector(left), pr = phrase_vector(right);
        if (pl && pr) {
            const double s = cosine(*pl, *pr);
            if (s > similarity) similarity = s;
        }
    }
    distance_cache_[{left, right}] = 1.0 - similarity;
    return 1.0 - similarity;
}

// --------------------------------------------------------------------------- Coster

double Coster::weight(const std::string& src, const std::string& dst) const {
    if (src == dst) return 0;
    return e_->normalised_distance(src, dst);
}

double Coster::weight(const std::string& src, NativeType st, const std::string& dst, NativeType dt) const {
    return weight(src, dst) * is_subset_of(st, dt, compat_);
}

std::int32_t Coster::int100(const std::string& src, NativeType st, const std::string& dst, NativeType dt) const {
    const double semantic = e_->normalised_distance(src, dst);
    return java::to_int(semantic * is_subset_of(st, dt, compat_) * 100.0);
}

}  // namespace onto
