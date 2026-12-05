// formallogic -- an LRAT proof checker, independent of the SAT solver that wrote the proof.
//
// A SAT solver's "unsatisfiable" is trusted only when its proof checks.  LRAT (Cruz-Filipe,
// Heule, Hunt, Kaufmann, Schneider-Kamp, CADE 2017) gives each clause it derives the clauses
// (by their identifiers) that make it follow by unit propagation: so checking is a linear
// replay -- assume the clause false, propagate the hints in order, each must be unit until the
// last is falsified.  The input clauses take, in order, the identifiers the proof's lemmas do not
// (see lrat.cpp); the proof must derive the empty clause.  RAT steps (negative hints) are not
// accepted: CaDiCaL does not write them for the problems here, and a proof with one is refused,
// not trusted.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <cstdint>
#include <istream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

#include <cadical.hpp>
#include <tracer.hpp>

namespace spec::lrat {

struct Check {
    bool ok = false;
    std::size_t lemmas = 0;  ///< clauses derived and checked
    std::string error;       ///< why not, when !ok
};

/// The proof (LRAT, text) of the clauses' unsatisfiability.
Check check(const std::vector<std::vector<int>>& clauses, std::istream& proof);

/// The clauses solved by a fresh CaDiCaL whose proof is checked as it is derived (Online): ok only
/// when the clauses are unsatisfiable and the proof of it checks; within `seconds` (0: no limit).
/// For a formula built elsewhere (IC3's invariant, which IC3ref does not prove in LRAT).
Check certify(const std::vector<std::vector<int>>& clauses, double seconds = 0);

/// The proof checked while the solver writes it, in memory: a CaDiCaL proof tracer, connected
/// before any clause is added (connect()), that checks each clause the solver derives by reverse
/// unit propagation along its antecedents -- the same rule as check() -- when it is derived.  An
/// original clause is accepted only if it is one the program gave (add()), as a set of literals;
/// a restored one only if it is the one weakened under that identifier; a step with a witness (RAT)
/// is refused.  After an unsatisfiable answer, conclude() asks the solver for its conclusion: the
/// empty clause, or a clause made of negated assumptions (the core of an incremental call with
/// assumptions), each derived and checked here.  No proof file, no second solve.
class Online : public CaDiCaL::Tracer {
public:
    Online() = default;
    Online(const Online&) = delete;
    Online& operator=(const Online&) = delete;
    /// disconnects from its solver (CaDiCaL deletes the tracers still connected when it is deleted:
    /// declare the solver before its Online, so the Online goes first)
    ~Online() override;
    /// connect to a solver still configuring (before its first clause)
    void connect(CaDiCaL::Solver& s);
    /// a clause the program adds (and gives the solver itself)
    void add(const std::vector<int>& clause);
    /// the assumptions of the coming solve, as given to the solver
    void assume(int lit);
    /// after the solver answered unsatisfiable (20): its conclusion, checked -- ok when the
    /// formula, or the formula and the assumptions given, are refuted by checked clauses
    Check conclude(CaDiCaL::Solver& s);
    std::size_t lemmas() const { return lemmas_; }
    bool failed() const { return !error_.empty(); }

    // the tracer's events
    void add_original_clause(int64_t id, bool, const std::vector<int>& c, bool restore) override;
    void add_derived_clause(int64_t id, bool, int witness, const std::vector<int>& c, const std::vector<int64_t>& chain) override;
    void delete_clause(int64_t id, bool, const std::vector<int>&) override;
    void weaken_minus(int64_t id, const std::vector<int>& c) override;
    void add_assumption_clause(int64_t id, const std::vector<int>& c, const std::vector<int64_t>& chain) override;
    void add_assumption(int lit) override;
    void reset_assumptions() override;
    void conclude_unsat(CaDiCaL::ConclusionType t, const std::vector<int64_t>& ids) override;

private:
    std::unordered_map<int64_t, std::vector<int>> db_, weakened_;
    std::map<std::vector<int>, std::size_t> given_;  ///< the program's clauses (sorted, unique), with multiplicity
    std::vector<int> assumptions_;
    std::vector<int64_t> assumption_clauses_;
    std::size_t lemmas_ = 0;
    std::string error_;
    bool concluded_ = false, refuted_ = false;
    std::vector<int> core_;  ///< the assumption clause concluded with
    std::vector<int> mine_;  ///< the assumptions the program gave for this query
    CaDiCaL::Solver* solver_ = nullptr;
    bool rup(int64_t id, const std::vector<int>& clause, const std::vector<int64_t>& chain);
    void fail(const std::string& why) {
        if (error_.empty()) error_ = why;
    }
};

}  // namespace spec::lrat
