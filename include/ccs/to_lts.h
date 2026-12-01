// formallogic -- CCS terms as an LTS of the HML library.
// GNU GPL v3 or later (see COPYING).
//
// build_graph (ccs/generate_lts.h) produces the reachable transition graph of a
// CCS term in its own representation.  ccs_to_lts numbers its states and
// returns it as the LTS / Rel structure that HML formulas are checked on, so
// CCS processes and While programs (mdf/program_graph.hpp) share one checker.
#ifndef CCS_TO_LTS_H
#define CCS_TO_LTS_H

#include <string>
#include <vector>

#include <ccs/ccs.h>
#include <hml/LTS.h>

struct CcsLts {
    LTS lts;                          ///< transitions labelled "a", "~a" (co-action) or "tau"
    size_t initial = 0;               ///< the state of the given term
    std::vector<std::string> states;  ///< states[q]: the CCS term of state q
};

/// The action as an LTS label: "a", "~a", or "tau".
std::string ccs_label(const act& a);

/// States are numbered in breadth-first order from the given term (state 0),
/// visiting successors in order of (label, target term), so the numbering is deterministic.
CcsLts ccs_to_lts(const ccs& term);

#endif  // CCS_TO_LTS_H
