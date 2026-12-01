// formallogic -- bridge between the dataflow library (mdf) and HML (hml).
// GNU GPL v3 or later (see COPYING).
//
// A While program as a labelled transition system (a *program graph*, as in
// Nielson & Nielson, "Formal Methods: An Appetizer"), in the LTS / Rel data
// structure of the HML library, so that HML formulas can be checked on it.
//
//   states       one per label l (the program point before block l), plus an
//                end state n = number of blocks, with no control transitions;
//   transitions  the flow of the program, labelled by the block executed:
//                  x1:=x1+x4    assignment            skip
//                  x2>=x1       test, true branch     !(x2>=x1)   test, false branch / loop exit
//   initial      init(S).
//
// Dataflow results can be attached to the states as self-loops with
// namespaced actions, e.g. "LV.exit:x2" at state l when x2 ∈ LV_exit(l).  HML
// then mixes control and data: <LV.exit:x2>tt means "x2 is live after the
// block at this state", [LV.exit:x2]ff means it is not.  Use the action-set
// argument of inv / pos / even / safe (hml/system.h) with control_actions()
// so that the temporal patterns follow program steps only.
#pragma once

#include <string>
#include <unordered_set>
#include <vector>

#include <hml/hml.h>

#include "mdf/analyses.hpp"
#include "mdf/fixed.hpp"

namespace mdf {

/// Source-like rendering used for actions and facts: x1+x4, (x1+x4)*(x2-x1), x2>=x1, !(b), b&&c.
std::string to_source(const Expr& e);
std::string to_source(const BExpr& b);

/// Dataflow facts as strings: a variable "x2", an expression "x1+x4", a definition "x1@3" / "x1@?".
std::string fact_string(nat var);
std::string fact_string(const Expr& e);
std::string fact_string(const RDef& d);

/// One control transition of the program graph.
struct ProgramStep {
    enum class Kind { assign, skip, test_true, test_false };
    size_t src;
    std::string action;
    size_t dst;
    Kind kind;
    nat var = 0;  ///< assigned variable (Kind::assign only)
};

class ProgramGraph {
public:
    explicit ProgramGraph(const Program& p);

    /// The LTS: control transitions plus any annotations added so far.
    const LTS& lts() const noexcept { return lts_; }
    size_t initial() const noexcept { return initial_; }
    size_t end() const noexcept { return end_; }
    const std::vector<ProgramStep>& steps() const noexcept { return steps_; }

    /// All actions of the program (no annotations): the set to give to inv/pos/even/safe.
    StringSet control_actions() const;
    /// Actions of the assignments to `var`.
    StringSet assignments_to(nat var) const;
    /// Actions of all assignments.
    StringSet assignments() const;
    /// Actions of the tests (both branches).
    StringSet tests() const;

    /// "LV.exit:x2": the self-loop action standing for a fact.
    static std::string fact_action(const std::string& analysis, const std::string& where, const std::string& fact);

    /// Attach a corrected (set-based) solution: at each state l, a self-loop
    /// "<analysis>.entry:<fact>" for each fact of entry(l), and ".exit:" likewise.
    template <class A>
    void annotate(const std::string& analysis, const fixed::Solution<A>& sol);
    /// Same for a faithful (list-based) solution, e.g. FixpointResult<A>::state.
    template <class A>
    void annotate(const std::string& analysis, const State<A>& st);

    /// The control transitions and annotations, as Rel triples (src \t label \t dst).
    const std::unordered_set<Rel>& relations() const noexcept { return rels_; }

private:
    void add_annotation(size_t state, const std::string& action);
    void rebuild() { lts_ = LTS(rels_); }

    std::vector<ProgramStep> steps_;
    std::unordered_set<Rel> rels_;
    LTS lts_;
    size_t initial_;
    size_t end_;
};

// --------------------------------------------------------------------------- HML helpers

/// The states of `lts` satisfying f (no recursion variables in f).
ResultSet holds(const LTS& lts, const hml_formula& f);
/// The solution of the last equation of a system.
ResultSet holds(const LTS& lts, const std::vector<System>& system);
/// Disjunction / conjunction of several formulas (ff / tt when empty).
hml_formula any_of(const std::vector<hml_formula>& fs);
hml_formula all_of(const std::vector<hml_formula>& fs);

// =========================================================================== implementation

template <class A>
void ProgramGraph::annotate(const std::string& analysis, const fixed::Solution<A>& sol) {
    for (size_t l = 0; l < sol.size(); ++l) {
        for (const A& d : sol[l].entry) add_annotation(l, fact_action(analysis, "entry", fact_string(d)));
        for (const A& d : sol[l].exit) add_annotation(l, fact_action(analysis, "exit", fact_string(d)));
    }
    rebuild();
}

template <class A>
void ProgramGraph::annotate(const std::string& analysis, const State<A>& st) {
    for (size_t l = 0; l < st.size(); ++l) {
        for (const A& d : st[l].first) add_annotation(l, fact_action(analysis, "entry", fact_string(d)));
        for (const A& d : st[l].second) add_annotation(l, fact_action(analysis, "exit", fact_string(d)));
    }
    rebuild();
}

}  // namespace mdf
