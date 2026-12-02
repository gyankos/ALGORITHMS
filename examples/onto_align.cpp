// formallogic -- align two ontologies (barbara files, or OWL/RDF Turtle with --rdf).
// Prints, for each (field refine, concept cost before assignment) setting, the
// alignment in the format of tests/onto/oracle/Oracle.java.
// GNU GPL v3 or later (see COPYING).
#include <fstream>
#include <iostream>
#include <memory>
#include <string>

#include "onto/alignment.hpp"

int main(int argc, char** argv) {
    std::string a, b, numberbatch, dot;
    bool rdf = false, java = false;
    for (int i = 1; i < argc; ++i) {
        const std::string s = argv[i];
        if (s == "--rdf") rdf = true;
        else if (s == "--java") java = true;
        else if (s == "--numberbatch" && i + 1 < argc) numberbatch = argv[++i];
        else if (s == "--dot" && i + 1 < argc) dot = argv[++i];
        else if (a.empty()) a = s;
        else b = s;
    }
    if (a.empty() || b.empty()) {
        std::cerr << "usage: onto_align [--java] [--rdf] [--numberbatch FILE] [--dot OUT] LEFT RIGHT\n"
                     "  --java  the original's behaviour exactly (default: the corrected alignment)\n";
        return 2;
    }
    try {
        const onto::Ontology l = rdf ? onto::Ontology::from_rdf_file(a) : onto::Ontology::from_file(a);
        const onto::Ontology r = rdf ? onto::Ontology::from_rdf_file(b) : onto::Ontology::from_file(b);
        std::unique_ptr<onto::Embedding> e;
        if (numberbatch.empty()) e = std::make_unique<onto::DiceDistance>(java);
        else e = std::make_unique<onto::Numberbatch>(numberbatch);
        for (bool refine : {false, true})
            for (bool before : {false, true}) {
                onto::OntologyAlignment al(l, r, *e, {java});
                const auto res = al.run(refine, before);
                std::cout << "RUN refine=" << (refine ? "true" : "false") << " before=" << (before ? "true" : "false") << "\n";
                for (const auto& line : res.lines()) std::cout << line << "\n";
                if (!dot.empty() && refine && before) {
                    std::ofstream(dot) << al.dot();
                }
            }
    } catch (const std::exception& ex) {
        std::cerr << "error: " << ex.what() << "\n";
        return 1;
    }
    return 0;
}
