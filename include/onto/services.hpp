// formallogic -- microservices with ontologies: concept-typed variables,
// function headers as concepts, and discovery by ontology alignment, on top of
// the components of ambient/architecture.hpp.
// GNU GPL v3 or later (see COPYING).
//
// A microservice is a component (one process, one invocation at a time) that
// exposes several functions and an ontology (onto/schema.hpp) describing its
// data.  On top of the architecture layer:
//
//  * Types.  A variable is a scalar typed by a native type (DOUBLE by default)
//    or a *record*: a variable of a concept of the service's ontology, made of
//    one register per native field of that concept ("Svc.var.field"; LIST
//    fields have no register: a register holds one value).
//
//  * Function headers are concepts.  The header of f(p1, …, pn) → r is the
//    concept named f whose fields are p1, …, pn and, last, f_result (the
//    return value); a record parameter is a field CONCEPT C.  The API ontology
//    of a service is its ontology plus the headers of its functions
//    (`api_ontology`).
//
//  * Direct calls stay what they are: a call of D.g from any service is the
//    function call of the architecture (handshake within a location, RPC by
//    messenger ambients across locations), parameters passed by position.  A
//    record argument is passed field by field; when its concept differs from
//    the parameter's (two ontologies), the fields are matched by the alignment
//    of the two services' ontologies (OntologyAlignment::run): the element
//    correspondence between the ontologies.
//
//  * Call-like probes ask for a function by meaning: probe(x, "name",
//    {{"arg", e}, …}) builds the concept "name" with the argument names as
//    fields and, last, name_result.  If some service has a function with that
//    name and exactly those parameter names, the probe is that call (exact
//    match, arguments passed by name).  Otherwise the probe is *discovered*:
//    for each service, the caller's ontology plus the probe concept is aligned
//    with the service's function headers (plus the concepts their record
//    parameters refer to: `header_ontology`); the probe concept is aligned to one
//    concept there, and when that concept is a function header whose
//    parameters all receive an argument from the field correspondences, the
//    function is a candidate, at the cost of the concept correspondence
//    probe ↦ header computed by the alignment (lower is better; an exact match
//    costs 0).  The candidate of lowest cost is called, and probe_result
//    receives g_result.  Integration is refused -- the composition aborted
//    with std::invalid_argument listing every service considered and why --
//    when no candidate is viable, or when the best cost is NaN (no field
//    correspondence at all) or above the threshold `max_cost` (unlimited by
//    default).
//
//  * A microservice architecture is a collection of microservices, and the
//    alignment is pairwise and directional, following the calls: when a
//    function of a calls a function of b, the ontology of a (left) is aligned
//    with the ontology of b (right).  If b also calls a, (b, a) is another,
//    distinct alignment.  `call_alignments` lists them after lowering.
//
//    All of this is static: alignments and probes are resolved when the
//    architecture is lowered, before it is deployed (compiled to ambients);
//    nothing is aligned at run time.
#pragma once

#include <limits>
#include <map>
#include <set>
#include <memory>
#include <optional>
#include <string>
#include <variant>
#include <vector>

#include "ambient/architecture.hpp"
#include "onto/alignment.hpp"

namespace onto::svc {

using amb::nat;
using mdf::BExpr;
using mdf::Expr;

/// A variable of a concept: one register per native field.
struct Record {
    std::string service;
    std::string name;
    std::string concept_name;
    std::vector<std::pair<std::string, nat>> fields;  ///< field ↦ register, in the concept's order
    std::optional<nat> field(const std::string& f) const;
};

using Value = std::variant<Expr, Record>;

struct Arg {
    std::string name;  ///< the argument's name (a field of the probe concept); ignored by direct calls
    Value value;
};

/// A parameter: a scalar register, or a record.
using Param = std::variant<nat, Record>;

/// A statement: the While statements of the architecture, plus record-aware
/// direct calls and probes.
struct SStm {
    enum class Kind { plain, seq, ite, loop, atomic, call, probe };
    Kind kind = Kind::plain;
    amb::arch::Stm plain;         ///< plain: any statement of the architecture (scalar direct calls included)
    std::vector<SStm> kids;
    std::optional<BExpr> cond;
    std::optional<nat> result;
    std::string service, function;  ///< call: the callee; probe: the probe's name in `function`
    std::vector<Arg> args;
    /// loop: an iteration bound certified elsewhere (amb::arch::Stm::bound)
    std::optional<amb::cost::Cost> bound;
    std::vector<Expr> bound_args;
    std::string bound_reason;
    int line = 0;  ///< the source line (0: none)
};

SStm stm(amb::arch::Stm s);
SStm seq(std::vector<SStm> ss);
SStm ite(BExpr b, SStm t, SStm f);
SStm loop(BExpr b, SStm body);
SStm atomic(SStm body);
/// x := D.g(args), with records allowed among the arguments
SStm call(std::optional<nat> x, std::string service, std::string function, std::vector<Value> args);
/// x := probe name(args): an exact match, or discovery by alignment
SStm probe(std::optional<nat> x, std::string name, std::vector<Arg> args);

struct Function {
    std::string name;
    std::vector<std::pair<std::string, Param>> params;  ///< name ↦ parameter
    SStm body;
    std::optional<Expr> result;
    std::optional<NativeType> result_type;  ///< DOUBLE if absent
    amb::arch::Api api;
};


/// How a probe was resolved.
struct Discovery {
    std::string where;    ///< "Svc.f"
    std::string probe;
    bool exact = false;
    std::string chosen;   ///< "Svc.g", empty if none
    double cost = 0;      ///< the alignment's cost of probe ↦ header (lower is better; 0 for an exact match)
    std::vector<std::pair<std::string, std::string>> mapping;  ///< probe argument ↦ parameter
    std::vector<std::string> candidates;                       ///< every service considered, with its outcome
    std::string to_string() const;
};

/// The element correspondence used to pass a record to a record parameter.
struct RecordMapping {
    std::string where, from, to;  ///< "Svc.f", "Onto.C", "Onto'.D"
    std::vector<std::pair<std::string, std::string>> fields;  ///< parameter field ↦ argument field
};

/// Identifiers as names: compares "mean_stars" as "mean stars" (function and
/// variable names use underscores where ontology names use spaces).
class IdentifierEmbedding : public Embedding {
public:
    explicit IdentifierEmbedding(Embedding& inner) : inner_(&inner) {}
    double normalised_distance(const std::string& l, const std::string& r) override;

private:
    Embedding* inner_;
};

class ServiceArchitecture {
public:
    explicit ServiceArchitecture(Embedding& e) : ids_(e), embedding_(&ids_) {}
    ServiceArchitecture(const ServiceArchitecture&) = delete;  // embedding_ points into this object
    ServiceArchitecture& operator=(const ServiceArchitecture&) = delete;

    /// Refuse a discovered function whose alignment cost exceeds c (default: no limit).
    void max_cost(double c) { max_cost_ = c; }
    double max_cost() const noexcept { return max_cost_; }

    /// The numbers of the variables (and locals, parameters, fields): the machine's -- an INTEGER a
    /// 64-bit integer, a DOUBLE a binary64, as the generated C++ holds them -- by default, or the
    /// exact tower (`arithmetic exact;`).  Applies to the registers declared before and after.
    void arithmetic(bool machine);
    bool machine_arithmetic() const noexcept { return machine_; }
    /// the numbers register x holds (as arithmetic() and exact_numbers() made them)
    mdf::Machine machine(nat x) const { return arch_.registers()[x].machine; }
    /// every register's name and kind
    const amb::RegisterTable& registers() const noexcept { return arch_.registers(); }
    /// a register that holds exact numbers whatever the arithmetic (a Christine natural)
    void exact_numbers(nat x) { exact_regs_.insert(x); apply_machine(x, types_.count(x) ? types_.at(x) : NativeType::STRING); }

    void location(const std::string& name) { arch_.location(name); }
    nat variable(const std::string& location, const std::string& name, std::optional<mdf::Number> init = {},
                 std::optional<amb::arch::Interval> invariant = {}, NativeType type = NativeType::DOUBLE, bool exact = false);
    /// Desired pathways (Chondamrongkul & Sun, SCP 2023): prune the connection
    /// from service a to service b -- discovery does not choose it, and a direct
    /// call over it refuses the composition -- or every connection to c.
    void forbid(const std::string& a, const std::string& b) { forbidden_.insert({a, b}); }
    void disable(const std::string& c) { forbidden_.insert({"*", c}); }
    bool forbidden(const std::string& a, const std::string& b) const {
        return forbidden_.contains({a, b}) || forbidden_.contains({"*", b});
    }
    /// A microservice: a component in `location`, with its ontology.
    void service(const std::string& name, const std::string& location, Ontology ontology = {});
    nat local(const std::string& service, const std::string& name, NativeType type = NativeType::DOUBLE);
    /// A variable of the concept `concept_name` of the service's ontology.
    Record record(const std::string& service, const std::string& name, const std::string& concept_name);
    void define(const std::string& service, Function f);
    void client(const std::string& name, const std::string& service, const std::string& function,
                std::vector<amb::InputMode> modes = {}, bool repeat = false);

    const Ontology& ontology(const std::string& service) const;
    /// The header concept of a function: name, parameters, name_result.
    ConceptDecl header(const std::string& service, const std::string& function) const;
    /// The service's ontology plus the headers of its functions.
    Ontology api_ontology(const std::string& service) const;
    /// What a probe is aligned with: the headers of the service's functions,
    /// plus the concepts their record parameters refer to (transitively) --
    /// not the other domain concepts, which a call cannot be.
    Ontology header_ontology(const std::string& service) const;
    std::optional<NativeType> type_of(nat x) const;

    /// Deployment: resolve the probes and the record arguments (statically),
    /// giving the plain architecture.  Throws std::invalid_argument when a
    /// probe has no viable alignment (the composition is aborted).
    amb::arch::Architecture lower();
    const std::vector<Discovery>& discoveries() const noexcept { return discoveries_; }
    const std::vector<RecordMapping>& record_mappings() const noexcept { return mappings_; }
    /// lower() and compile.
    amb::arch::Compiled compile(const amb::arch::CompileOptions& opt = {});

    /// The (cached) alignment of two services' ontologies (run(true, true)),
    /// directed: from the caller's ontology (left) to the callee's (right).
    const Alignment& alignment(const std::string& from_service, const std::string& to_service);
    /// After lower(): one directed alignment per pair of distinct services
    /// (a, b) such that a function of a calls a function of b, following the
    /// calls of the deployed architecture.  (a, b) and (b, a) are distinct.
    struct CallAlignment {
        std::string caller, callee;  ///< services
        std::vector<std::string> calls;  ///< "a.f -> b.g"
        const Alignment* alignment;
    };
    const std::vector<CallAlignment>& call_alignments() const noexcept { return call_alignments_; }

private:
    struct Svc {
        std::string name, location;
        Ontology ontology;
        std::vector<Function> functions;
    };
    const Svc& svc(const std::string& name) const;
    const Function& fn(const std::string& service, const std::string& name) const;
    amb::arch::Stm lower(const SStm& s, const Svc& caller, const Function& f);
    amb::arch::Stm lower_(const SStm& s, const Svc& caller, const Function& f);
    amb::arch::Stm lower_call(const Svc& caller, const Function& f, std::optional<nat> x, const Svc& callee,
                              const Function& g, const std::vector<std::optional<Value>>& by_param);
    std::vector<Expr> pass(const Svc& caller, const Function& f, const Svc& callee, const std::string& pname,
                           const Param& p, const Value& v);
    std::optional<amb::arch::Stm> discover(const SStm& s, const Svc& caller, const Function& f);
    NativeType value_type(const Value& v) const;
    /// Does the function `from` ("Svc.f") call `target`, transitively, by the calls known so far?
    bool reaches(const std::string& from, const std::string& target) const;

    IdentifierEmbedding ids_;
    Embedding* embedding_;
    amb::arch::Architecture arch_;
    std::vector<Svc> services_;
    std::map<nat, NativeType> types_;
    bool machine_ = true;
    std::set<nat> exact_regs_;
    void apply_machine(nat x, NativeType t);
    struct ClientDecl {
        std::string name, service, function;
        std::vector<amb::InputMode> modes;
        bool repeat;
    };
    std::vector<ClientDecl> clients_;
    std::vector<Discovery> discoveries_;
    std::vector<RecordMapping> mappings_;
    std::vector<CallAlignment> call_alignments_;
    std::map<std::string, std::set<std::string>> resolved_;
    std::set<std::pair<std::string, std::string>> forbidden_;  ///< "Svc.f" ↦ functions its probes resolved to
    std::map<std::pair<std::string, std::string>, Alignment> alignments_;
    bool lowered_ = false;
    double max_cost_ = std::numeric_limits<double>::infinity();
};

}  // namespace onto::svc
