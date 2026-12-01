// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// The example programs of the .ma files (all_lib.ma and the commented
// examples of dataflow.ma, AEan.ma, RDan.ma, VBEan.ma, LVan.ma).
#pragma once

#include <string>
#include <utility>
#include <vector>

#include "mdf/mdf.hpp"

namespace examples {

using namespace mdf;

// "Definizione di alcune costanti d'esempio" -- values as in all_lib.ma,
// including aV = 11 = aU.
constexpr nat aX = 1, aY = 2, aZ = 3, aA = 4, aB = 5, aN = 6, aM = 7, aR = 8, aS = 9, aT = 10, aU = 11, aV = 11;

inline const Expr vX = Var(aX), vY = Var(aY), vZ = Var(aZ), vA = Var(aA), vB = Var(aB), vN = Var(aN),
                  vM = Var(aM), vR = Var(aR), vS = Var(aS), vT = Var(aT), vU = Var(aU), vV = Var(aV);

// dataflow.ma: (5<- Nat 2) \jj (6 <- Nat 3) \jj While ⊤ do 6<- Nat 3 done
inline Stm ex() { return assign(5, Nat(2)) >> assign(6, Nat(3)) >> While(tt(), assign(6, Nat(3))); }

// AEan.ma
inline Stm software2() {
    return assign(aX, vX + vA) >>
           While((vX + vA) >= (Nat(2) * vA),
                 assign(aA, vX - Nat(1)) >> (assign(aX, vX + vA) >> assign(aB, Nat(2) * vA)));
}
inline Stm software() {
    return assign(aX, vX + vA) >>
           While((vX + vA) >= (Nat(2) * vA),
                 assign(aA, vA + Nat(1)) >> (assign(aX, vX + vA) >> assign(aB, Nat(2) * vA)));
}

// RDan.ma
inline Stm luglio1_2011() {
    return assign(aX, Nat(1)) >>
           (assign(aY, Nat(2)) >> assign(aA, vX) >>
            While(vB >= Nat(2), assign(aA, vX + vY) >> (assign(aY, vB) >> assign(aB, vB - Nat(1)))));
}

// VBEan.ma
inline Stm profe_1() {
    return se(vA >= vB, assign(aZ, vB - vA) >> assign(aY, vA - vB), assign(aZ, vA - vB) >> assign(aY, vB - vA));
}

// LVan.ma
inline Stm profe_2() {
    return assign(aX, Nat(2)) >>
           (assign(aY, Nat(4)) >>
            (assign(aX, Nat(1)) >> (se(vY >= vX, assign(aZ, vY), assign(aZ, vY * vY)) >> assign(aX, vZ))));
}

// all_lib.ma
inline Stm maggio24_2012() {
    return While(vX >= vA - vB, se(vA >= vB, assign(aX, (vA - vB) * vX), assign(aX, (vA - vB) * vX)));
}
inline Stm e15_giugno_2012() {
    return assign(aS, Nat(1)) >>
           While(vN >= Nat(0), se(vN >= Nat(0), assign(aR, vS + Nat(1)) >> assign(aN, vN - Nat(1)),
                                  assign(aR, vS + Nat(1)) >> assign(aS, vR - Nat(1))));
}
inline Stm ex_test() {
    return assign(aB, vY - vX) >> assign(aA, vX + vY) >> assign(aX, (vX + vY) * (vY - vX));
}
inline Stm ex_6giu11() {
    return se(vX >= vY, assign(aZ, vX + vY) >> assign(aV, vX - vY), assign(aZ, vY - vX) >> assign(aV, vX + vY)) >>
           assign(aX, (vX + vY) * (vY - vX));
}
inline Stm e5_luglio_2012() {
    return assign(aZ, vX - vY) >>
           While(vX >= vY, se(vX - vY >= vU, assign(aX, vX - vU), assign(aY, vY - vU)) >> assign(aZ, vX - vY));
}

/// All example programs, by name.
inline std::vector<std::pair<std::string, Stm>> all() {
    return {{"ex", ex()},
            {"software", software()},
            {"software2", software2()},
            {"luglio1_2011", luglio1_2011()},
            {"profe_1", profe_1()},
            {"profe_2", profe_2()},
            {"maggio24_2012", maggio24_2012()},
            {"e15_giugno_2012", e15_giugno_2012()},
            {"ex_test", ex_test()},
            {"ex_6giu11", ex_6giu11()},
            {"e5_luglio_2012", e5_luglio_2012()}};
}

}  // namespace examples
