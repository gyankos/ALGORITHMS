// formallogic -- "Generate CAF (C++)": the deployed architecture of a specification as a C++
// project on the C++ Actor Framework (CAF, https://github.com/actor-framework/actor-framework).
//
//  * One actor per location (a blocking actor: one invocation at a time, as a component of the
//    architecture), holding the location's variables and the state of the services deployed
//    there (their locals, records, parameters).  A call within a location is a function call;
//    across locations, a request message (call_atom, "S.f", arguments) answered with the result,
//    the steps run, the services involved and the runtime errors.
//  * The While bodies are compiled to C++, on the same numbers and safe mathematics as the
//    simulation (mdf::Number, mdf::apply: the runtime/ folder is copied from this library), so
//    the answers are the same.  Probes are calls of the functions they were resolved to at
//    deployment; records are passed field by field through the alignment's correspondences;
//    the Christine calls are already While (private code of their service).
//  * The contracts are checked at run time (requires, ensures, bounds, the locations'
//    invariants), as are the inadmissible steps of the safe mathematics: each is a runtime error.
//  * cluster.ini: [cluster] num_workers (CAF's scheduler threads), nodes = ["host:port", …]
//    (none: every location in this process); [placement] Location = node index (default: round
//    robin).  A location is published at its node's port + its index among all locations
//    (CAF's middleman: publish / remote_actor).
//  * The control terminal interprets calls of the orchestration language: `S.f(1, 2)`, a client
//    by its intent's name (`alice`, with its data) or with arguments (`alice(4, 2)`: a client is
//    a function of its arguments); it prints the result, the predicted cost (the CerCo bound of
//    the function, evaluated on the arguments) and the actual one (the steps the generated code
//    ran, with the same cost labels), the services involved, and the runtime errors.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <string>

#include "spec/spec.hpp"

namespace spec::caf {

/// The project's files (relative path ↦ content).  `report` is the report of the specification
/// (run), whose `deployed` specification is realised; its costs give the predictions.
std::map<std::string, std::string> generate(const Report& report);

/// generate, then write the files under `dir` (created); returns the paths written.
std::vector<std::string> write(const Report& report, const std::string& dir, bool with_caf = true);

}  // namespace spec::caf
