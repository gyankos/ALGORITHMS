// formallogic -- code generation: the bodies of the functions a specification
// declares without one (`function f(…) …;`: the API fixed) or does not
// declare at all (called in the requirements: the API derived), as While
// code with the function extension (calls, atomic blocks, returns) -- the
// abstract syntax of the language, added to the services, which are then
// deployed and verified as if written by hand.  The requirements -- Declare
// and HML -- are read as follows.
//
//  * Who calls whom.  An explicit act `link A.f -> B.g` (in a diamond, a
//    Declare argument or a required pathway) makes A.f call B.g.  Otherwise
//    an inclusion: Response, ChainResponse, AltResponse, Succession or
//    ChainSuccession(call A.f, call B.g) -- the use case A.f <<include>> B.g
//    -- makes A.f call B.g; of several includers, those nearest to the users'
//    entry points.  The intents' functions are called by the users.
//  * In which order.  Precedence-like and response-like clauses between two
//    callees of one function order them (a topological order, ties by first
//    mention).
//  * With which data -- the Galois connection backwards.  The conditions on
//    a call (its `where`, `[call T.g] {…}`, `<call T.g> {…}`) are polyhedra
//    over the callee's parameters and what the caller sees (its parameters,
//    its service's locals, its location's variables, the results of its
//    earlier calls).  An equality fixes a parameter (an argument
//    expression); a range alone, a constant inside it; what remains after
//    forgetting the parameters -- pre(⊤, params, C) -- is a guard: the call
//    is made only when it holds (on shared variables the test is atomic and
//    the call follows on its outcome).  A parameter left free is received as
//    an input of the caller (if its API is not fixed); otherwise the
//    generation fails.
//  * What the function does to its location.  Equalities on its location's
//    variables in the conditions on its return (`[return S.f] {…}`), where
//    old(x) is the value at its call (a ghost local captured at the start),
//    are assignments; S.f.result fixes the result (kept in the local
//    f_result).  Updates of variables with an invariant are clamped into it
//    (max/min), so that the interval analysis proves it; updates are atomic.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <optional>
#include <string>
#include <vector>

#include "spec/polyhedra.hpp"
#include "spec/spec.hpp"

namespace spec::gen {

/// A function of the generated specification: spec.services[service].functions[function].
struct FunctionRef {
    std::size_t service = 0, function = 0;
    const FunctionDecl& in(const Specification& s) const { return s.services.at(service).functions.at(function); }
    const Service& owner(const Specification& s) const { return s.services.at(service); }
    friend bool operator==(const FunctionRef&, const FunctionRef&) = default;
};

/// A decision of the generator, with the constructs it is about.
struct Decision {
    enum class Kind {
        created_location,  ///< a location its requirements' variables need (`target`: one of them)
        created_variable,  ///< a variable of a location (`target`), its initial value `expr`, its invariant `range`
        created_service,   ///< a service called in the requirements, not declared
        created_function,  ///< a function called in the requirements, not declared (API derived)
        caller,            ///< `in` calls `callee` (`requirement`: the link or the inclusion)
        argument,          ///< the parameter `target` of `callee` gets `expr` (`from`: the call's conditions)
        input,             ///< the parameter `target` of `callee` is received as a new parameter of `in`
        guard,             ///< the call of `callee` is made when `guard` holds (`from`: pre(⊤, params, C))
        ghost,             ///< old(`target`) is captured at the start of `in`
        update,            ///< `target` := `expr` before `in` returns (clamped into its invariant if any)
        result,            ///< `in` returns `expr`
        precondition       ///< `in`, whose API is open, requires its parameter `target` in `range` (it passes it to `callee`)
    };
    Kind kind = Kind::caller;
    FunctionRef in;
    std::optional<FunctionRef> callee;
    std::optional<Target> target;
    std::optional<Interval> range;
    std::optional<Expr> expr;
    std::optional<Cond> guard;
    std::optional<poly::Polyhedron> from;
    std::optional<Hml> requirement;
    std::string to_string(const Specification& s) const;
};

/// Why something could not be generated, with the constructs at fault.
struct Failure {
    enum class Kind {
        no_location,         ///< a service to create, with no location to put it in
        no_caller,           ///< a function to generate that nothing calls and no user invokes
        cycle,               ///< the order of a function's calls is cyclic
        unsatisfiable,       ///< the conditions on a call (or a return) have no solution
        invisible,           ///< a guard or an argument needs a variable the caller cannot see
        fixed_api,           ///< a parameter left free, and the caller's API is fixed
        unknown_function     ///< a call of a function of a service that is not there
    };
    Kind kind = Kind::no_caller;
    std::optional<FunctionRef> in;
    std::optional<ActionSpec> act;
    std::optional<Cond> cond;
    std::optional<Target> target;
    std::string to_string(const Specification& s) const;
};

struct Synthesis {
    Specification spec;                 ///< the specification with the generated code in its services
    std::vector<FunctionRef> generated;  ///< the functions whose bodies were generated
    std::vector<Decision> decisions;
    std::vector<Failure> failures;
    bool ok() const { return failures.empty(); }
};

/// Whether the specification has functions to generate: declared without a body, or called
/// in the requirements of a declared service that does not define them.
bool needs_synthesis(const Specification& s);

Synthesis synthesise(const Specification& s);

/// The conditions on [call S.g] and [return S.g] read in one function's scope -- on a return, g's;
/// on a call, its caller's (when one function calls S.g):  old(X) is the ghost the function keeps of
/// X at its call (old(X, S.f)); T.h.result the local its own call of T.h keeps the result in; on a
/// return, X the snapshot of its atomic effect (new(X, S.f)), when the function keeps them.
void scope_conditions(Specification& s);

/// The concrete syntax of a function, of a service.
std::string print(const FunctionDecl& f, int indent = 2);
std::string print(const Service& s);
std::string print(const Location& l);

}  // namespace spec::gen
