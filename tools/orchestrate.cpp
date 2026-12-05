// formallogic -- orchestrate: read a specification in the orchestration
// language (grammar/Orchestration.g4), deploy it (probes resolved by
// alignment, connections pruned after the desired pathways), verify it
// (contracts, deadlocks, pathways, HML properties on the runs of the users'
// intents) and, if it is correct, certify the cost of every function and of
// every user's computation, with the fee.
// GNU GPL v3 or later (see COPYING).
//
// usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parametric-states N (0: none)] [--parametric-seconds S] [--keep-dead] [--parse-only] [--expand] [--json] [--deployed] [--caf DIR] [--parametric] [--requirements [--machine BITS | --exact] [--threads N] [--no-ic3] [--float 32|64] [--depth K] [--timeout S]]
//   --requirements  only decide whether the requirements can hold together (the Reducer, then
//                   their graph), with machine data by default (64-bit INTEGER, binary64 DOUBLE; --exact:
//                   the exact tower); --machine BITS: with BITS-bit integers (bit-precise, BMC and
//                   k-induction on CaDiCaL, IC3 in a child process), --threads N (0: IC3 alone),
//                   --no-ic3, --float 32|64 (a DOUBLE: binary32 or binary64), --depth K (longest run, largest k),
//                   --timeout S (seconds for each decision with machine data, every engine and its
//                   certificate: 0 none, default 60)
//   --expand  print the specification with its @inject "file" directives expanded
//   --json    print what the IDE's dashboard shows (spec/ide.hpp), as JSON
//   --deployed  print the specification as deployed: for a declarative one, the one generated
//   --parametric  print every function and client as a parametric automaton (registers, transactions)
//   --caf DIR  write the deployed architecture as a C++ project on the C++ Actor Framework (spec/caf.hpp)
// exit: 0 certified, 1 not correct, 2 a syntax or usage error.
#include <cstdlib>
#include <iostream>

#include "spec/caf.hpp"
#include "spec/ide.hpp"
#include "spec/reducer.hpp"
#include "spec/spec.hpp"

int main(int argc, char** argv) {
    std::string file;
    spec::RunOptions opt;
    std::string caf_dir;
    bool parse_only = false, expand_only = false, json = false, deployed = false, parametric = false;
    bool requirements = false;
    unsigned machine_bits = 0, threads = 2;
    bool exact_numbers = false;
    bool ic3 = true;
    unsigned float_bits = 64;
    std::size_t depth = 32;
    double timeout = 60.0;
    for (int i = 1; i < argc; ++i) {
        const std::string a = argv[i];
        if (a == "--numberbatch" && i + 1 < argc) opt.numberbatch_override = argv[++i];
        else if (a == "--max-states" && i + 1 < argc) opt.max_states = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--parametric-states" && i + 1 < argc) opt.parametric_max_states = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--keep-dead") opt.eliminate_dead = false;
        else if (a == "--parametric-seconds" && i + 1 < argc) opt.parametric_seconds = std::strtod(argv[++i], nullptr);
        else if (a == "--parse-only") parse_only = true;
        else if (a == "--expand") expand_only = true;
        else if (a == "--json") json = true;
        else if (a == "--deployed") deployed = true;
        else if (a == "--parametric") parametric = true;
        else if (a == "--caf" && i + 1 < argc) caf_dir = argv[++i];
        else if (a == "--requirements") requirements = true;
        else if (a == "--machine" && i + 1 < argc) machine_bits = static_cast<unsigned>(std::strtoul(argv[++i], nullptr, 10));
        else if (a == "--no-ic3") ic3 = false;
        else if (a == "--exact") exact_numbers = true;
        else if (a == "--float" && i + 1 < argc) float_bits = static_cast<unsigned>(std::strtoul(argv[++i], nullptr, 10));
        else if (a == "--threads" && i + 1 < argc) threads = static_cast<unsigned>(std::strtoul(argv[++i], nullptr, 10));
        else if (a == "--depth" && i + 1 < argc) depth = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--timeout" && i + 1 < argc) timeout = std::strtod(argv[++i], nullptr);
        else if (file.empty() && a[0] != '-') file = a;
        else {
            std::cerr << "usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parametric-states N (0: none)] [--parametric-seconds S] [--keep-dead] [--parse-only] [--expand] [--json] [--deployed] [--caf DIR] [--parametric] [--requirements [--machine BITS | --exact] [--threads N] [--no-ic3] [--float 32|64] [--depth K] [--timeout S]]\n";
            return 2;
        }
    }
    if (file.empty()) {
        std::cerr << "usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parametric-states N (0: none)] [--parametric-seconds S] [--keep-dead] [--parse-only] [--expand] [--json] [--deployed] [--caf DIR] [--parametric] [--requirements [--machine BITS | --exact] [--threads N] [--no-ic3] [--float 32|64] [--depth K] [--timeout S]]\n";
        return 2;
    }
    if (deployed) {
        try {
            std::cout << spec::ide::deployed_source(file);
            return 0;
        } catch (const std::exception& e) {
            std::cerr << e.what() << "\n";
            return 2;
        }
    }
    if (json) {
        spec::ide::CompileOptions o;
        o.max_states = opt.max_states;
        std::cout << spec::ide::compile(file, {}, o) << "\n";
        return 0;
    }
    spec::Specification s;
    try {
        if (expand_only) {
            std::cout << spec::expand_file(file).text;
            return 0;
        }
        s = spec::parse_file(file);
    } catch (const spec::ParseError& e) {
        std::cerr << (e.file.empty() ? file + ":" : std::string()) << e.what() << "\n";
        return 2;
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\n";
        return 2;
    }
    if (requirements) {
        std::vector<spec::Hml> reqs;
        for (const auto& p : s.properties)
            if (!p.deadlockfree) reqs.push_back(p.formula);
        auto o = spec::reducer::options_of(s);
        // machine data by default (the specification's `arithmetic`); --exact: the exact tower
        if (exact_numbers) o.machine = false;
        if (machine_bits > 0) {
            o.machine = true;
            o.machine_bits = machine_bits;
        }
        o.threads = threads;
        o.ic3 = ic3;
        o.timeout = timeout;
        o.float_bits = float_bits == 32 ? 32 : 64;
        try {
            const auto d = spec::reducer::decide(reqs, o, s.equations, 20000, depth);
            std::cout << d.to_string();
            return d.decision == spec::reducer::Decision::unsatisfiable ? 1 : 0;
        } catch (const std::exception& e) {
            std::cerr << e.what() << "\n";
            return 2;
        }
    }
    if (parse_only) {
        std::cout << file << ": architecture " << s.name << ", " << s.ontologies.size() << " ontologies, " << s.locations.size()
                  << " locations, " << s.services.size() << " services, " << s.intents.size() << " intents, " << s.pathways.size()
                  << " pathways, " << s.properties.size() << " properties\n";
        return 0;
    }
    try {
        const spec::Report r = spec::run(s, opt);
        std::cout << r.to_string();
        if (parametric) {
            std::cout << "\n== parametric automata (registers with no value; transactions [guard] {updates} call)\n";
            for (const auto& l : r.parametric) std::cout << l.to_string();
        }
        if (!caf_dir.empty()) {
            const auto files = spec::caf::write(r, caf_dir);
            std::cout << "== CAF project: " << files.size() << " files written to " << caf_dir << "\n";
        }
        return r.certified ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << "\n";
        return 2;
    }
}
