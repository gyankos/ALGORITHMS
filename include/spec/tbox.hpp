// formallogic -- the TBox of a specification: description-logic axioms (a
// SROIQ-like fragment) over the concepts and fields of the flat ontologies,
// for what Declare and HML cannot say -- the structure of the data, its
// constituents, multiplicities, ownership, keys.  The ontologies stay flat (no
// classes are added to them); their fields are the roles, and they contribute
// implicit axioms: a field of type T restricts its values (C ⊑ ∀f.T), a field
// that is not a LIST has at most one value (C ⊑ ≤1 f).
//
// Reasoning is finite model finding: the data of a program is finite, so the
// question is whether a finite interpretation of at most `bound` individuals
// satisfies the axioms.  Each question is encoded in propositional logic (one
// variable per individual and atomic concept, per pair and object role, per
// individual, value and data role, Tseitin variables for the subconcepts,
// counters for the number restrictions) and solved with CaDiCaL.  A model
// found is a proof of (finite) satisfiability; none up to the bound is
// reported as such, not as a proof of unsatisfiability.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

#include "onto/schema.hpp"
#include "spec/spec.hpp"

namespace spec::tbox {

/// A finite interpretation: individuals 0 … size-1.
struct Model {
    std::size_t size = 0;
    std::vector<std::vector<std::string>> concepts;  ///< per individual, its atomic concepts
    struct Edge {
        std::size_t from;
        std::string role;
        std::size_t to;
    };
    struct Datum {
        std::size_t from;
        std::string role, value;  ///< value: a literal, or "a T" for a value of type T
    };
    std::vector<Edge> edges;
    std::vector<Datum> data;
    std::string to_string() const;
};

class Reasoner {
public:
    /// Throws std::invalid_argument on an ill-formed TBox (a data role used as
    /// an object role, an inverse data role, …).
    Reasoner(const std::vector<Axiom>& axioms, const std::vector<onto::Ontology>& ontologies, std::size_t bound);

    std::size_t bound() const noexcept { return bound_; }
    const std::vector<Axiom>& implicit_axioms() const noexcept { return implicit_; }
    /// The atomic concept names (the ontologies' and the TBox's).
    std::vector<std::string> concept_names() const;

    /// A smallest model in which the concept has an instance (individual 0).
    std::optional<Model> satisfiable(const DLConcept& c) const;
    /// A smallest model of the axioms.
    std::optional<Model> consistent() const;
    /// C ⊑ D in every model of at most `bound` individuals.
    bool entails(const DLConcept& c, const DLConcept& d) const;
    /// Every "no model of n individuals" the answers rest on was re-proved with an LRAT proof
    /// and the proof checked (spec/lrat.hpp); a proof that does not check throws.  These count them.
    std::size_t proofs() const noexcept { return proofs_; }
    std::size_t lemmas() const noexcept { return lemmas_; }

private:
    std::vector<Axiom> axioms_, implicit_;
    std::size_t bound_;
    std::vector<std::string> names_;
    std::map<std::string, bool> data_role_;           ///< role ↦ is a data role
    std::map<std::string, onto::NativeType> type_of_; ///< data role ↦ its type, if known
    std::optional<Model> solve(const std::optional<DLConcept>& instance) const;
    mutable std::size_t proofs_ = 0, lemmas_ = 0;
};

/// Reason about the TBox of a specification (if any).
TBoxReport reason(const Specification& s);

/// The ontology a TBox describes, when the specification declares none (a fully declarative
/// one): every concept it names, with a field per role restricting it -- R : CONCEPT "D" for
/// ∃/∀/≥/≤/= R.D (a LIST unless at most one), a native field for a data role (= 1 Id) or a
/// value set, the field of D for an inverse role ∃R⁻.D on C (D has R : LIST CONCEPT C), the
/// keys' roles, and "isa" : CONCEPT "D" for C ⊑ D.  nullopt without a TBox.
std::optional<OntologyDecl> ontology_of_tbox(const Specification& s, const std::string& name = "TBox");

}  // namespace spec::tbox
