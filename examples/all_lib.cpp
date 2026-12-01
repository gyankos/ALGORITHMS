// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Port of dataflow/all_lib.ma: the example programs and the `example … =?.
// normalize` queries, which in Matita display the normal form of a term.
// Here each query prints that value instead.  The examples that are
// commented out in the .ma files (dataflow.ma, AEan.ma, RDan.ma, LVan.ma,
// VBEan.ma, all_lib.ma) are run as well; their headings say where they come from.
//
// This program uses the faithful port (namespace mdf); its output is checked
// byte for byte against tests/reference/all_lib.expected.  See compare.cpp for
// the corrected analyses (namespace mdf::fixed).
#include <iostream>

#include "programs.hpp"

using namespace mdf;
using namespace examples;

namespace {

template <class T>
void query(const std::string& title, const T& value) {
    std::cout << "== " << title << '\n' << value << "\n\n";
}

template <class A>
void query_approx(const std::string& title, const List<State<A>>& approx) {
    std::cout << "== " << title << '\n';
    print_approx(std::cout, approx);
    std::cout << '\n';
}

}  // namespace

int main() {
    // ----------------------------------------------------------------- dataflow.ma
    query("[dataflow.ma] ex: stmc ex", stmc(ex()));

    // ----------------------------------------------------------------- AEan.ma (commented examples)
    {
        const Program p(software());
        query("[AEan.ma] blocks_Test: blocks software", p.blocks());
        query("[AEan.ma] labels_Test: stmc software", p.labelled());
        query("[AEan.ma] flow_Test: flow software", p.flow());
        query_approx("[AEan.ma, extra] approx_AE 4 software", approx_AE(4, p));
        query_approx("[AEan.ma, extra] approx_AE 4 software2", approx_AE(4, Program(software2())));
    }

    // ----------------------------------------------------------------- RDan.ma (commented example)
    query_approx("[RDan.ma] rt2: approx_RD 8 luglio1_2011", approx_RD(8, Program(luglio1_2011())));

    // ----------------------------------------------------------------- VBEan.ma (commented example)
    query_approx("[VBEan.ma] vbt: approx_VB 4 profe_1", approx_VB(4, Program(profe_1())));

    // ----------------------------------------------------------------- LVan.ma (commented example)
    {
        const Program p(profe_2());
        query("[LVan.ma] labels_TestLV: stmc profe_2", p.labelled());
        query("[LVan.ma] flow_TestLV: flow profe_2", p.flow());
        query_approx("[LVan.ma] lvt: approx_LV 8 profe_2", approx_LV(8, p));
    }

    // ----------------------------------------------------------------- all_lib.ma
    {
        const Program p(maggio24_2012());  // commented in the original
        query("[all_lib.ma] blocks_Test: blocks maggio24_2012", p.blocks());
        query("[all_lib.ma] labels_Test: stmc maggio24_2012", p.labelled());
        query("[all_lib.ma] flow_Test: flow maggio24_2012", p.flow());
        query_approx("[all_lib.ma] at: approx_AE 4 maggio24_2012", approx_AE(4, p));
    }
    {
        const Program p(e15_giugno_2012());  // commented in the original
        query("[all_lib.ma] teste15L: stmc e15_giugno_2012", p.labelled());
        query("[all_lib.ma] flow15L: flow e15_giugno_2012", p.flow());
        query_approx("[all_lib.ma] teste15: approx_LV 5 e15_giugno_2012", approx_LV(5, p));
    }
    query_approx("[all_lib.ma] t_66: approx_VB 4 ex_test", approx_VB(4, Program(ex_test())));
    query_approx("[all_lib.ma] t_66: approx_VB 8 ex_6giu11", approx_VB(8, Program(ex_6giu11())));
    {
        const Program p(e5_luglio_2012());
        query("[all_lib.ma] t_5lu: stmc e5_luglio_2012", p.labelled());
        query("[all_lib.ma] f_5lu: flow e5_luglio_2012", p.flow());
        query_approx("[all_lib.ma] c_5lu: approx_VB 8 e5_luglio_2012", approx_VB(8, p));
    }

    // ----------------------------------------------------------------- fixed points (addition)
    // The same iteration as approx_XY, continued until a step changes nothing.
    const auto fix = [](const std::string& title, const auto& r) {
        std::cout << "== [fixpoint] " << title << ": "
                  << (r.converged ? "converged after " : "NOT converged after ") << r.iterations << " steps\n";
        print_state(std::cout, r.state);
        std::cout << '\n';
    };
    fix("solve_AE software", solve_AE(Program(software())));
    fix("solve_AE maggio24_2012", solve_AE(Program(maggio24_2012())));
    fix("solve_RD luglio1_2011", solve_RD(Program(luglio1_2011())));
    fix("solve_VB profe_1", solve_VB(Program(profe_1())));
    fix("solve_VB e5_luglio_2012", solve_VB(Program(e5_luglio_2012())));
    fix("solve_LV profe_2", solve_LV(Program(profe_2())));
    fix("solve_LV e15_giugno_2012", solve_LV(Program(e15_giugno_2012())));
    return 0;
}
