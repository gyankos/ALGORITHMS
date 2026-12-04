// formallogic -- the bridge to IC3ref (Bradley's reference IC3), kept in its own translation unit:
// IC3ref's headers bring `using namespace std` and minisat's names with them, and are compiled as
// the C++11 they were written in.
//
// IC3ref's own modelFromAiger is not used: it passes `offset += 1, offset += num_inputs,
// offset + num_latches` as three arguments of one call, whose order of evaluation C++ leaves
// unspecified -- GCC evaluates them right to left, so the model gets inputs, latches and gates at
// the wrong offsets (an assertion in minisat, or a wrong answer without assertions).  model_of
// below is the same reading with the offsets computed in order.
// GNU GPL v3 or later (see COPYING); IC3ref, minisat and aiger are MIT-licensed.
extern "C" {
#include "aiger.h"
}
#include "IC3.h"
#include "Model.h"

namespace spec { namespace bitprecise {

namespace {

Minisat::Lit lit_of(const VarVec& vars, unsigned l) { return vars[l >> 1].lit(aiger_sign(l)); }

/// The model of a reencoded AIGER (inputs, then latches, then gates) with one bad literal.
Model* model_of(aiger* aig) {
    VarVec vars(1, Var("false"));
    LitVec init, constraints, next;
    for (unsigned i = 0; i < aig->num_inputs; ++i) vars.push_back(Var("i" + std::to_string(i)));
    for (unsigned i = 0; i < aig->num_latches; ++i) vars.push_back(Var("l" + std::to_string(i)));
    AigVec gates;
    for (unsigned i = 0; i < aig->num_ands; ++i) {
        vars.push_back(Var("r" + std::to_string(i)));
        const Minisat::Lit lhs = vars.back().lit(false);
        gates.push_back(AigRow(lhs, lit_of(vars, aig->ands[i].rhs0), lit_of(vars, aig->ands[i].rhs1)));
    }
    for (unsigned i = 0; i < aig->num_latches; ++i) {
        const Var& latch = vars[1 + aig->num_inputs + i];
        const unsigned r = aig->latches[i].reset;
        if (r < 2) init.push_back(latch.lit(r == 0));
        next.push_back(lit_of(vars, aig->latches[i].next));
    }
    for (unsigned i = 0; i < aig->num_constraints; ++i) constraints.push_back(lit_of(vars, aig->constraints[i].lit));
    const Minisat::Lit err = lit_of(vars, aig->bad[0].lit);
    const std::size_t inputs = 1, latches = inputs + aig->num_inputs, reps = latches + aig->num_latches;
    return new Model(vars, inputs, latches, reps, init, constraints, next, err, gates);
}

}  // namespace

/// 1: the property holds (no bad state reachable); 0: a bad state is reachable; -1: not a model.
/// Once per process: IC3ref numbers its variables from a global counter.
int ic3_check(aiger* g) {
    if (aiger_check(g) || g->num_bad != 1) return -1;
    aiger_reencode(g);
    Model* m = model_of(g);
    const bool holds = IC3::check(*m);
    delete m;
    return holds ? 1 : 0;
}

} }  // namespace spec::bitprecise
