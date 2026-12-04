// formallogic -- parametric verification: the runs of the clients as parametric use cases, for every
// value of their parameters in their contracts at once.
// GNU GPL v3 or later (see COPYING).
//
// A state is a term of the compiled system (Multi-CCS, ambients), a registry -- every register holds
// a linear expression over the clients' parameters ($client.argk), never a number they would be
// instantiated with -- and a path condition, a polyhedron over the parameters (spec/polyhedra.hpp:
// exact, on rationals, integer-tightened).  A client reads its arguments as parameters; its contract
// is assumed (data outside it is not an instance: the Runs' form refuses it).  A test splits a state
// only when the path condition does not decide it; min, max and abs split by cases; what is not
// linear (a product of two parameters, a function of one) becomes a fresh symbol with no constraint
// -- an over-approximation, noted.  Every state is also split on the properties' data conditions
// (the atoms), so that each is decided in every state and the logic is exact on this LTS: a formula
// that fails, fails for the instances of the failing state's path condition -- one is given.
// A loop whose number of iterations depends on a parameter unrolls as far as the contract allows.
#pragma once

#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "ambient/data.hpp"
#include "spec/polyhedra.hpp"

namespace spec::sym {

/// A structured value in the registry (tuples, tagged unions): its tag and its fields, each a
/// linear expression over the parameters or again a structured value
struct SData;
using SDataP = std::shared_ptr<const SData>;
struct SVal {
    poly::Linear lin;
    SDataP data;  ///< set: a structured value
    std::string to_string() const;
};
struct SData {
    std::string tag;
    std::vector<SVal> fields;
};

struct State {
    std::shared_ptr<const amb::Term> term;   ///< interned: one per control point
    std::map<amb::nat, poly::Linear> store;  ///< the registers with a value
    std::map<amb::nat, SDataP> data;         ///< the registers with a structured value
    std::vector<poly::Constraint> pc;        ///< the path condition (a conjunction), over the parameters
    bool aborted = false;
    std::size_t ctrl = 0;                    ///< the control point (the term's number)
};

struct Lts {
    std::vector<State> states;
    struct Edge {
        std::size_t src = 0, dst = 0;
        std::string label;
        /// the constraints of the target's path condition that the fold then forgot (on the
        /// parameters no register holds any more): along a run, these and the states' path
        /// conditions make the run's condition (a forgotten parameter never comes back)
        std::vector<poly::Constraint> pre;
    };
    std::vector<Edge> edges;
    std::size_t initial = 0;
    std::vector<poly::Constraint> initial_pc;  ///< the initial state's, before the fold
    bool complete = true;
    std::set<std::string> approximations;  ///< what was not linear (an over-approximation)
};

/// The parametric LTS of the system: the clients' arguments are parameters ($<register>); `atoms` are
/// split on in every state; `reals`: the registers that are not integers (the others are tightened)
Lts explore(const amb::P& system, const amb::Defs& defs, const amb::RegisterTable& regs, const amb::Options& opt,
            const std::vector<mdf::BExpr>& atoms, std::size_t max_states, const std::set<amb::nat>& reals = {},
            const std::vector<poly::Constraint>& assume = {}, double seconds = 0);

/// b in s for every instance of its path condition (a state is split on its atoms: decided), or
/// nullopt when b is not linear there
std::optional<bool> holds(const State& s, const mdf::BExpr& b);

/// An instance of a state: values of the parameters satisfying its path condition ("" if none)
std::string witness(const State& s);
/// An instance of the run initial = q0 -> … -> qn (by its steps): the conjunction of their conditions
std::string witness(const Lts& l, const std::vector<std::size_t>& steps);

}  // namespace spec::sym
