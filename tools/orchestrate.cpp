// formallogic -- orchestrate: read a specification in the orchestration
// language (grammar/Orchestration.g4), deploy it (probes resolved by
// alignment, connections pruned after the desired pathways), verify it
// (contracts, deadlocks, pathways, HML properties on the runs of the users'
// intents) and, if it is correct, certify the cost of every function and of
// every user's computation, with the fee.
// GNU GPL v3 or later (see COPYING).
//
// usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only]
// exit: 0 certified, 1 not correct, 2 a syntax or usage error.
#include <cstdlib>
#include <iostream>

#include "spec/spec.hpp"

int main(int argc, char** argv) {
    std::string file;
    spec::RunOptions opt;
    bool parse_only = false;
    for (int i = 1; i < argc; ++i) {
        const std::string a = argv[i];
        if (a == "--numberbatch" && i + 1 < argc) opt.numberbatch_override = argv[++i];
        else if (a == "--max-states" && i + 1 < argc) opt.max_states = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--parse-only") parse_only = true;
        else if (file.empty() && a[0] != '-') file = a;
        else {
            std::cerr << "usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only]\n";
            return 2;
        }
    }
    if (file.empty()) {
        std::cerr << "usage: orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only]\n";
        return 2;
    }
    spec::Specification s;
    try {
        s = spec::parse_file(file);
    } catch (const spec::ParseError& e) {
        std::cerr << file << ":" << e.what() << "\n";
        return 2;
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\n";
        return 2;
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
        return r.certified ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << "\n";
        return 2;
    }
}
