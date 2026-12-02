// formallogic -- string and vector similarities for ontology alignment
// (port of it.giacomobergami.similarity).
// GNU GPL v3 or later (see COPYING).
//
//  * `dice_bigram`: LowConfidenceRank.sim, the "Strike a Match" letter-pair
//    similarity 2|P(a) ∩ P(b)| / (|P(a)| + |P(b)|) on lower-cased words.
//  * `Numberbatch`: ConceptNet5SingleConceptSimilarity.  It loads ConceptNet
//    Numberbatch word vectors, from the English file numberbatch-en-19.08.txt.gz
//    (bare words, which the original downloads) or from the multilingual
//    numberbatch-19.08.txt.gz (/c/<language>/<word> URIs, which the original
//    does not read: give a language, e.g. "en", to keep one), plain or gzipped.  The distance of two names is 1
//    minus the best cosine between the vectors of the vocabulary entries whose
//    bigram similarity to each name is at least maxTheta (0.8).
//  * `DiceDistance`: 1 - dice_bigram, an embedding that needs no data (used
//    for the tests and as a default).
//  * BERT (easy-bert) is not ported: implement `Embedding` to plug in any model.
//  * `Coster`: semantic distance × type compatibility (is_subset_of).
#pragma once

#include <map>
#include <optional>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

#include <Eigen/Dense>

#include "onto/schema.hpp"

namespace onto {

/// IEmbedding: a normalised distance between names, in [0, 1].
class Embedding {
public:
    virtual ~Embedding() = default;
    virtual double normalised_distance(const std::string& left, const std::string& right) = 0;
};

/// LowConfidenceRank.sim.  Words are separated by whitespace; with
/// `java_compat`, an empty word (two whitespace characters in a row, or a
/// leading one) throws std::invalid_argument where the original throws;
/// otherwise empty words are skipped.
double dice_bigram(const std::string& a, const std::string& b, bool java_compat = false);

class DiceDistance : public Embedding {
public:
    explicit DiceDistance(bool java_compat = false) : compat_(java_compat) {}
    double normalised_distance(const std::string& l, const std::string& r) override { return 1.0 - dice_bigram(l, r, compat_); }

private:
    bool compat_;
};

/// EmbeddingFactory.kernel / kernel_n, with Java's arithmetic: each product is
/// a float, the sum a double.
double kernel(const std::vector<float>& a, const std::vector<float>& b);
double kernel_n(const std::vector<float>& a, const std::vector<float>& b);
/// Cosine similarity in double precision (Eigen).
double cosine(const Eigen::VectorXd& a, const Eigen::VectorXd& b);

class Numberbatch : public Embedding {
public:
    /// How a name is given a vector.
    ///  lookup   the original: the vocabulary entries within bigram similarity
    ///           max_theta of the whole name (a multi-word name absent from the
    ///           vocabulary has none, and is at distance 1 from everything);
    ///  average  also the average of its words' vectors (each word: its entry,
    ///           or else its closest entry by bigram similarity, if within
    ///           max_theta); the similarity is the better of the two.
    enum class Phrases { lookup, average };
    /// Load a Numberbatch file (first line: header; then "word v1 … vn", or
    /// "/c/<language>/<word> v1 … vn" in the multilingual file).
    /// `language`: keep only that language ("" for all; the English file's
    /// words count as "en").  With several languages, a word present in more
    /// than one keeps the vector of its last line.
    explicit Numberbatch(const std::string& path, std::string language = "", double max_theta = 0.8,
                         Phrases phrases = Phrases::lookup);
    double normalised_distance(const std::string& left, const std::string& right) override;
    std::size_t size() const noexcept { return vectors_.size(); }
    /// The vocabulary entries with bigram similarity ≥ max_theta.
    std::vector<std::string> filter_by_max_val(const std::string& word) const;
    const std::vector<float>* vector(const std::string& word) const;
    /// The average of the vectors of the words of a name (Phrases::average), if any word has one.
    std::optional<Eigen::VectorXd> phrase_vector(const std::string& name) const;

private:
    void line(const std::string& l);
    double max_theta_;
    std::string language_;
    Phrases phrases_;
    std::unordered_map<std::string, std::vector<float>> vectors_;
    // memoisation (the results are those of the uncached computation)
    mutable std::unordered_map<std::string, std::vector<std::string>> filter_cache_;
    std::map<std::pair<std::string, std::string>, double> distance_cache_;
};

/// Coster.
class Coster {
public:
    explicit Coster(Embedding& e, bool java_compat = false) : e_(&e), compat_(java_compat) {}
    bool java_compat() const noexcept { return compat_; }
    /// 0 if the names are equal, else the embedding's distance
    double weight(const std::string& src, const std::string& dst) const;
    /// weight × is_subset_of(srcType, dstType)
    double weight(const std::string& src, NativeType st, const std::string& dst, NativeType dt) const;
    /// (int)(distance × is_subset_of × 100) -- note: no shortcut for equal names, as in the original
    std::int32_t int100(const std::string& src, NativeType st, const std::string& dst, NativeType dt) const;
    Embedding& embedding() const noexcept { return *e_; }

private:
    Embedding* e_;
    bool compat_;
};

}  // namespace onto
