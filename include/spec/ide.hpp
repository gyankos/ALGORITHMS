// formallogic -- the exports of the IDE and dashboard (tools/ide): JSON documents built from a
// specification file, its injections, its compilation and its runs.
//
//   outline(path, buffers)   fast, for editing: the injections (a tree, with the circular or
//                            unreadable ones), the diagnostics (parse errors at their file, line
//                            and column), the declarations (where each is, in which file), the
//                            symbols for the hints (services and functions with their APIs,
//                            locations and variables, ontologies, concepts and fields, users).
//   compile(path, buffers)   the outline, and everything the dashboard draws:
//     * blocks     the specification, expanded (the injected files' text in place), one block per
//                  declaration, and the generated code (When functions are generated) -- each with
//                  the place it was declared in;
//     * report     the verification: properties, pathways, contracts, answers, costs (CerCo),
//                  the TBox, the generation and the placement;
//     * ontologies their concepts and fields (an entity-relationship diagram each);
//     * alignments every ordered pair of ontologies, aligned (min-cost max-flow), with the concept
//                  and field correspondences and their costs; the probes resolved and the
//                  connections the system uses, with the alignments they rest on;
//     * plantuml   the component diagram (users as actors, services in their locations, the
//                  calls, the forbidden connections), each element linked to its declaration;
//     * lts        the runs of the intents: states with the registers' values, steps with the
//                  function, user or link performing them, and for every property and pathway
//                  the states and steps it is about (a shortest run for a required pathway).
//
// `buffers` maps paths to unsaved contents (they take the place of the files on disk).
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <string>

namespace spec::ide {

using Buffers = std::map<std::string, std::string>;

struct CompileOptions {
    std::size_t max_states = 200000;  ///< of the LTS of the intents
    bool lts = true;                  ///< export the LTS
    /// The clients as parametric use cases, instantiated here: intent declarations ("intent u :
    /// S.f(1, 2);", one or more) replacing the specification's for this run (the Runs' form)
    std::string intents;
};

std::string outline(const std::string& path, const Buffers& buffers = {});
std::string compile(const std::string& path, const Buffers& buffers = {}, const CompileOptions& options = {});
/// The specification as it is deployed, in the language's own syntax: for a declarative one, the
/// specification generated from it (the blocks of compile(), one after the other).  It parses,
/// deploys and verifies as it is.
std::string deployed_source(const std::string& path, const Buffers& buffers = {}, const CompileOptions& options = {});
/// "Generate CAF (C++)": the deployed architecture written to `dir` as a C++ project on the C++
/// Actor Framework (spec/caf.hpp).  JSON: {dir, files, certified, errors}; with errors (a
/// specification that does not deploy) nothing is written.
std::string generate_caf(const std::string& path, const std::string& dir, const Buffers& buffers = {}, const CompileOptions& options = {});
/// The keywords of the language (JSON array).
std::string keywords();
/// The Christine prover (the IDE's Christine tab, à la Matita): the script's sentences [0, upto)
/// executed -- the sentences (offsets in UTF-16 units), how far it went, the error, the goals, the
/// proof so far as a While program, the nCic browser (JSON)
std::string christine_step(const std::string& script, std::size_t upto);

}  // namespace spec::ide
