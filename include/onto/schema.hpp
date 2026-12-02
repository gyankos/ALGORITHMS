// formallogic -- simple ontologies (concepts with typed fields), after
// datagram-db/simple-ontology-alignment (Giacomo Bergami, 2024; GPL-2.0-or-later).
// GNU GPL v3 or later (see COPYING).
//
// An ontology is a set of concepts; a concept maps field names either to a
// native type (STRING, DOUBLE, INTEGER, BOOLEAN, DATE, DAY, MONTH, WEEK, YEAR,
// and their LIST_ variants) or to another concept of the same ontology
// (possibly a LIST of it).  The concept graph must be acyclic, self-references
// apart (`check_if_ok`).
//
// Sources:
//  * the "barbara" syntax of the original (src/main/antlr4/barbara.g4):
//        "Facebook" { concept "User" { "Name": STRING  "Friend": LIST CONCEPT "User" } }
//    parsed by a hand-written parser for the same grammar (`Ontology::parse`);
//  * OWL / RDFS in Turtle or N-Triples, through the serd RDF library
//    (`Ontology::from_rdf`): classes become concepts, datatype properties
//    fields typed by their xsd range, object properties concept references.
//
// The iteration orders of the original's HashMaps are kept (java_order.hpp):
// concepts are listed, and fields iterated, in Java's order.
#pragma once

#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "onto/java_order.hpp"

namespace onto {

enum class NativeType {
    STRING, LIST_STRING, DOUBLE, LIST_DOUBLE, INTEGER, LIST_INTEGER, BOOLEAN, LIST_BOOLEAN,
    DATE, LIST_DATE, DAY, LIST_DAY, MONTH, LIST_MONTH, WEEK, LIST_WEEK, YEAR, LIST_YEAR,
    CONCEPT, LIST_CONCEPT
};
const char* to_string(NativeType t);
std::optional<NativeType> native_type(const std::string& name);
/// NativeTypes.asList() -- faithfully, WEEK.asList() is WEEK.
NativeType as_list(NativeType t);
/// NativeTypes.isSubsetOf: 1.0 if equal, 1.1 if src converts to dst (transitively), else 2.
/// The conversions: a type to its list; BOOLEAN → INTEGER → DOUBLE; DAY, WEEK,
/// MONTH, YEAR → DATE and DOUBLE; every native type → STRING.  With
/// `java_compat` (the original), list types convert to STRING as well; without
/// (corrected), they do not, and LIST_a → LIST_b whenever a → b.
double is_subset_of(NativeType src, NativeType dst, bool java_compat = false);

class Concept;
class Ontology;

/// A field of a concept: a native type, or a reference to a concept.
struct Member {
    std::string name;             ///< the property's semantic name (the field name for native fields)
    NativeType type = NativeType::STRING;  ///< the native type (CONCEPT for a concept)
    const Concept* target = nullptr;      ///< the referenced concept, if any
    const Concept* ancestor = nullptr;     ///< the concept declaring the field
    bool is_concept() const noexcept { return target != nullptr; }
    /// IConcept.getType(): CONCEPT for a concept (even a LIST of it)
    NativeType get_type() const noexcept { return target ? NativeType::CONCEPT : type; }
    /// getSemanticName(): the field name, or the referenced concept's name
    const std::string& semantic_name() const;
};

class Concept {
public:
    explicit Concept(std::string name) : name_(std::move(name)) {}
    const std::string& name() const noexcept { return name_; }
    /// field name ↦ member, in Java's iteration order
    const java::JMap<std::string, Member>& mapping() const noexcept { return mapping_; }
    const std::set<std::string>& list_properties() const noexcept { return list_; }

    /// Names of the concepts reachable from this one (itself included).
    void collect_concepts(std::set<std::string>& out) const;
    /// Concept.countConceptNodes: the native fields of the concepts reachable.
    int count_concept_nodes(std::set<std::string>& visited) const;
    /// Equality as in the original (name, reachable concepts, list properties).
    std::string equality_key() const;

private:
    friend class Ontology;
    std::string name_;
    java::JMap<std::string, Member> mapping_;
    std::set<std::string> list_;
};

/// A declaration, before the references are resolved.
struct FieldDecl {
    std::string name;
    bool list = false;
    std::optional<NativeType> type;  ///< a native type, or
    std::string target;             ///< a concept name
};
struct ConceptDecl {
    std::string name;
    std::vector<FieldDecl> fields;
};

class Ontology {
public:
    Ontology() = default;
    Ontology(const Ontology& o);
    Ontology& operator=(const Ontology& o);
    Ontology(Ontology&&) noexcept = default;
    Ontology& operator=(Ontology&&) noexcept = default;

    /// Build from declarations, exactly as the original's parser does (a later
    /// declaration of an already declared concept is ignored).  Throws
    /// std::invalid_argument on a reference to an undeclared concept.
    static Ontology assemble(std::string name, const std::vector<ConceptDecl>& decls);
    /// The barbara syntax (throws std::invalid_argument with line:column on errors).
    static Ontology parse(const std::string& text);
    static Ontology from_file(const std::string& path);
    /// OWL / RDFS (Turtle, or N-Triples) through serd.
    static Ontology from_rdf(const std::string& text, const std::string& name = {},
                             const std::string& base_uri = "http://example.org/");
    static Ontology from_rdf_file(const std::string& path, const std::string& name = {});

    const std::string& name() const noexcept { return name_; }
    /// The concepts, in the original's order (the values of a Java HashMap).
    std::vector<const Concept*> concepts() const;
    const Concept* find(const std::string& target) const;
    /// Ontology.countConceptNodes()
    int count_concept_nodes() const;
    /// No cycles among concepts (self-references allowed).
    bool check_if_ok() const;
    /// The declarations (to rebuild or extend the ontology).
    std::vector<ConceptDecl> declarations() const;
    /// barbara syntax
    std::string to_barbara() const;

private:
    std::string name_;
    std::vector<std::unique_ptr<Concept>> concepts_;  ///< Java order
    std::vector<ConceptDecl> decls_;
};

}  // namespace onto
