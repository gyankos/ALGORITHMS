// formallogic -- ontology alignment by minimum-cost maximum flow: a faithful
// C++ port of datagram-db/simple-ontology-alignment (OntologyAlignment,
// Correspondence, Alignment, MinCostMaxFlow, LabelledMatrix).
// GNU GPL v3 or later (see COPYING).
//
// The algorithm (OntologyAlignment.run):
//  1. Flow network.  The source is the left ontology, the sink the right one.
//     Each concept is a node, linked to its fields (a field typed by a concept
//     is that concept's node); left edges go ontology → concept → field, right
//     ones field → concept → ontology.  Every left field is joined to every
//     right field (pairs of concepts, recursively into their concept-typed
//     fields) with capacity 1 and cost ⌊100 · d(name, name') · t(type, type')⌋,
//     d the embedding's distance and t the type compatibility (1, 1.1 or 2).
//     "Bogus" nodes give every concept an expensive overflow path.
//  2. Min-cost max-flow (successive shortest paths with potentials).  Each
//     augmenting path concept → field → field' → concept' is a field
//     correspondence; its concept pair a candidate concept correspondence,
//     whose cost is its share of the total flow cost.
//  3. Refinement, per pair of concepts: field costs recomputed from the names
//     and types (recomputeFieldCostByNormalization); unmatched native fields
//     matched to their cheapest counterpart (doFieldRefine); unmatched
//     concept-typed fields matched through the concept correspondences
//     (doConceptCostEvaluateBeforeAssignment: before or after choosing, for
//     each left concept, its cheapest right concept).
//  4. Final cost = d(concept names) + mean field cost + number of unmatched fields.
//
// The port keeps the original's behaviour, quirks included (the tests compare
// it with the Java original, run on the JDK): HashMap iteration orders, the
// jgrapht simple graph that ignores repeated edges, the cost matrix filled from
// the edge objects (the right ontology's bogus edges point at the sink), the
// deduplication of field pairs by (name, type), the partition of the right
// fields looked up in the left concept, DoubleStream sums, Java int arithmetic.
// Where the original would throw (a NullPointerException, a ClassCastException),
// the port throws std::runtime_error.
#pragma once

#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include <Eigen/SparseCore>

#include "onto/schema.hpp"
#include "onto/similarity.hpp"

namespace onto {

// --------------------------------------------------------------------------- min-cost max-flow

/// MinCostMaxFlow (Bellman-Ford with potentials, adjacency matrices), with Java int arithmetic.
class MinCostMaxFlow {
public:
    static constexpr std::int32_t INF = 2147483647 / 2 - 1;
    struct Result {
        double total_flow = 0, total_cost = 0;
        /// (cost of the augmentation, inner nodes of its path), a Java HashSet
        java::JSet<std::pair<std::int32_t, std::vector<std::int32_t>>> mined_paths;
    };
    Result max_flow(const std::vector<std::vector<std::int32_t>>& cap, const std::vector<std::vector<std::int32_t>>& cost,
                    int src, int sink, std::int32_t max_flow);

private:
    bool search(int src, int sink);
    int n_ = 0;
    std::vector<bool> found_;
    const std::vector<std::vector<std::int32_t>>* cap_ = nullptr;
    const std::vector<std::vector<std::int32_t>>* cost_ = nullptr;
    std::vector<std::vector<std::int32_t>> flow_;
    std::vector<std::int32_t> dad_, dist_, pi_;
};

// --------------------------------------------------------------------------- results

/// "Ontology", "Ontology.Concept" or "Ontology.Concept.field".
struct ConceptPath {
    std::string ontology, concept_name, field;
    std::string to_string() const;
    friend auto operator<=>(const ConceptPath&, const ConceptPath&) = default;
};

struct AlignmentToken {
    ConceptPath src, dst;
    double score = 0;
};

/// The result: concept correspondences, each with its field correspondences.
/// As in the original, a concept correspondence without field correspondences
/// is not listed.
class Alignment {
public:
    Alignment(std::string src, std::string dst) : src_(std::move(src)), dst_(std::move(dst)) {}
    const std::string& source() const noexcept { return src_; }
    const std::string& target() const noexcept { return dst_; }
    void add(const AlignmentToken& concept_token, const AlignmentToken& field);
    /// sorted by source, then target
    std::vector<AlignmentToken> concepts() const;
    std::vector<AlignmentToken> fields(const AlignmentToken& concept_token) const;
    /// The concept correspondence of a source concept, if any.
    std::optional<AlignmentToken> of(const std::string& src_concept) const;
    /// Lines "CONCEPT a -> b cost" / "FIELD a.f -> b.g cost" (%.9f), sorted.
    std::vector<std::string> lines() const;
    std::string to_string() const;

private:
    std::string src_, dst_;
    std::vector<std::pair<AlignmentToken, std::vector<AlignmentToken>>> items_;
};

/// A candidate correspondence between two concepts, with its field map.
struct Correspondence {
    const Concept* left;
    const Concept* right;
    double overall_cost = 0;
    /// left field ↦ (right field ↦ cost); the inner maps are shared by copies (as in Java)
    java::JMap<std::string, std::shared_ptr<java::JMap<std::string, double>>> map;

    void put(const std::string& src, const std::string& dst, double cost, double correction);
    double map_cost() const;
    std::shared_ptr<Correspondence> update_over_fields(const Coster& c) const;
    void self_update_with_concept_alignment(
        const java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>& corr2);
    void finalize_cost(const Coster& c);
    void recompute_field_cost(const Coster& c);
};

/// LabelledMatrix: a sparse matrix with labelled rows and columns (Eigen, for EJML).
class LabelledMatrix {
public:
    LabelledMatrix(std::vector<std::string> rows, std::vector<std::string> cols);
    bool put(const std::string& row, const std::string& col, double v);
    double get(const std::string& row, const std::string& col) const;
    /// nullopt unless the columns of this are the rows of rhs
    std::optional<LabelledMatrix> mult(const LabelledMatrix& rhs) const;
    LabelledMatrix transpose() const;
    const std::vector<std::string>& rows() const noexcept { return rows_; }
    const std::vector<std::string>& cols() const noexcept { return cols_; }
    const Eigen::SparseMatrix<double>& matrix() const noexcept { return m_; }

    class Builder {
    public:
        void put(const std::string& row, const std::string& col, double v) { m_[row][col] = v; }
        std::set<std::string> rows() const;
        std::set<std::string> cols() const;
        /// nullopt if some row or column is not among the given ones
        std::optional<LabelledMatrix> generate(const std::vector<std::string>& rows, const std::vector<std::string>& cols) const;

    private:
        std::map<std::string, std::map<std::string, double>> m_;
    };

private:
    std::vector<std::string> rows_, cols_;
    std::map<std::string, int> r_, c_;
    Eigen::SparseMatrix<double> m_;
};

// --------------------------------------------------------------------------- the alignment

class OntologyAlignment {
public:
    /// Throws std::invalid_argument if an ontology has cycles (UnformattedOntology).
    OntologyAlignment(const Ontology& src, const Ontology& dst, Embedding& embedding);

    /// run(doFieldRefine, doConceptCostEvaluateBeforeAssignment)
    Alignment run(bool field_refine = true, bool concept_cost_before_assignment = true);

    /// The flow network in Graphviz (exportGraph).
    std::string dot();
    /// The candidate correspondences found by the flow (before refinement).
    const java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>& flow_correspondences();
    /// Field-to-field similarity from the flow (fieldCorrespondenceMatrix).
    const LabelledMatrix::Builder& field_matrix();

private:
    struct Edge {
        int src, dst, capacity, cost;  // the edge object's own fields
        friend bool operator==(const Edge&, const Edge&) = default;
    };
    int surf(const Concept& c, int side, int max_opposite);
    int surf(const Ontology& o, int side, int max_opposite);
    bool establish(const Member* sm, const Concept* sc, const Member* dm, const Concept* dc);
    bool establish_fields(const Member& s, const Member& d);
    bool add_edge(int u, int v, Edge e);
    void flooding();
    java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>> fieldwise(bool refine, bool before);
    std::string from_idx(int x) const;

    const Ontology& src_;
    const Ontology& dst_;
    Coster coster_;
    bool flooded_ = false;
    int ai_ = 0;
    int global_n_ = 0;
    std::string names_[2];
    int ids_[2] = {0, 0};
    std::map<std::string, int> visited_[2];
    std::map<int, std::string> visited_inv_[2];
    std::map<std::pair<std::string, std::string>, int> field_[2];
    std::map<int, std::pair<std::string, std::string>> field_inv_[2];
    std::map<int, int> bogus_;
    std::vector<std::tuple<int, int, Edge>> edges_;   ///< insertion order
    std::set<std::pair<int, int>> endpoints_;
    std::set<std::string> pairs_seen_;               ///< the HashSet s
    java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>> simple_;
    java::JMap<std::pair<std::string, std::string>, double> over_cost_;
    LabelledMatrix::Builder field_matrix_;
};

}  // namespace onto
