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
#include <istream>
#include <string>
#include <vector>

namespace spec::lrat {

struct Check {
    bool ok = false;
    std::size_t lemmas = 0;  ///< clauses derived and checked
    std::string error;       ///< why not, when !ok
};

/// The proof (LRAT, text) of the clauses' unsatisfiability.
Check check(const std::vector<std::vector<int>>& clauses, std::istream& proof);

/// The clauses re-solved by a fresh CaDiCaL writing an LRAT proof, and the proof checked by
/// check(): ok only when the clauses are unsatisfiable and the proof of it checks.  The proof is a
/// temporary file, removed afterwards (kept, with the clauses beside it, when the environment
/// variable FORMALLOGIC_KEEP_PROOFS is set).
Check certify(const std::vector<std::vector<int>>& clauses);

}  // namespace spec::lrat
