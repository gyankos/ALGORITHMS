// formallogic -- dead code, relative to the clients' API.
// GNU GPL v3 or later (see COPYING).
//
// The clients are the only entry points of an orchestration: code no client's chain of calls can
// run is dead.  An abstract interpretation over the interval domain (mdf/interval.hpp: the Galois
// connection between sets of numbers and intervals; mdf/contract.hpp: the abstract stores and the
// abstract tests), interprocedural and forward, from the clients:
//   * a client calls its function with any argument its contract admits (the use case is
//     parametric): the entry store of a client's function is its contract;
//   * a call D.g(args) proceeds only with arguments in g's contract (otherwise it aborts): the
//     abstract arguments, met with that contract, are joined into g's entry store -- g is reachable,
//     and analysed (again) when its entry store grows (a worklist, to the least fixpoint; the
//     lattice has infinite height: a function's entry is widened after a few growths);
//   * a location variable may change between any two statements (other processes): it is read as
//     its invariant; a component's own registers keep their value between calls: read as unknown
//     at a function's entry; a call's result is its callee's `ensures` interval;
//   * a test whose abstract filter is unreachable on one side has a dead branch there: for every
//     instance of every client (sound: the abstraction over-approximates); a loop whose test is
//     false at its entry never runs its body.
// The functions not reached, and the registers no reached code accesses, are dead too.
#pragma once

#include <map>
#include <set>
#include <string>
#include <utility>

#include "ambient/architecture.hpp"
#include "mdf/contract.hpp"

namespace amb::arch {

struct DeadCode {
    std::set<std::string> reachable;                        ///< "C.f", from the clients
    std::set<std::pair<std::string, int>> dead_then;        ///< ("C.f", line of the test): its then-branch never runs
    std::set<std::pair<std::string, int>> dead_else;        ///< … its else-branch never runs
    std::set<std::pair<std::string, int>> dead_loop;        ///< a loop whose body never runs
    std::set<nat> used;                                     ///< the registers reached code reads or writes
    std::map<std::string, mdf::absint::AbsStore> entry;     ///< the abstract arguments each reached function gets
    std::size_t analyses = 0;                               ///< function bodies analysed (the worklist's work)
    bool dead(const std::string& fn) const { return !reachable.contains(fn); }
};

DeadCode dead_code(const Architecture& a, const mdf::MathConfig& math = {});

}  // namespace amb::arch
