// formallogic -- the Python module (nanobind) used by the IDE's server (tools/ide/server.py):
// the orchestration language as a library.  Each function returns a JSON document (spec/ide.hpp).
// GNU GPL v3 or later (see COPYING).
#include <nanobind/nanobind.h>
#include <nanobind/stl/map.h>
#include <nanobind/stl/string.h>

#include "spec/ide.hpp"

namespace nb = nanobind;
using namespace nb::literals;

NB_MODULE(formallogic, m) {
    m.doc() = "The orchestration language (grammar/Orchestration.g4): outline, compile and run specifications";
    m.def(
        "outline",
        [](const std::string& path, const std::map<std::string, std::string>& buffers) {
            nb::gil_scoped_release unlocked;
            return spec::ide::outline(path, buffers);
        },
        "path"_a, "buffers"_a = std::map<std::string, std::string>{},
        "The injections, diagnostics, declarations and symbols of a specification file (JSON).");
    m.def(
        "compile",
        [](const std::string& path, const std::map<std::string, std::string>& buffers, std::size_t max_states, bool lts, const std::string& intents) {
            nb::gil_scoped_release unlocked;
            spec::ide::CompileOptions o;
            o.max_states = max_states;
            o.lts = lts;
            o.intents = intents;
            return spec::ide::compile(path, buffers, o);
        },
        "path"_a, "buffers"_a = std::map<std::string, std::string>{}, "max_states"_a = 200000, "lts"_a = true, "intents"_a = "",
        "Compile, deploy and verify a specification file: everything the dashboard shows (JSON).");
    m.def(
        "generate_caf",
        [](const std::string& path, const std::string& dir, const std::map<std::string, std::string>& buffers, std::size_t max_states) {
            nb::gil_scoped_release unlocked;
            spec::ide::CompileOptions o;
            o.max_states = max_states;
            return spec::ide::generate_caf(path, dir, buffers, o);
        },
        "path"_a, "dir"_a, "buffers"_a = std::map<std::string, std::string>{}, "max_states"_a = 200000,
        "Write the deployed architecture as a C++ project on the C++ Actor Framework (JSON: dir, files, certified, errors).");
    m.def("keywords", &spec::ide::keywords, "The keywords of the language (JSON).");
    m.def(
        "christine_step",
        [](const std::string& script, std::size_t upto) {
            nb::gil_scoped_release unlocked;
            return spec::ide::christine_step(script, upto);
        },
        "script"_a, "upto"_a,
        "The Christine prover: the script executed up to a sentence -- goals, the proof as a program, the browser (JSON).");
}
