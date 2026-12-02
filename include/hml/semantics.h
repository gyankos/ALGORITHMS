/*
 * semantics.h
 * This file is part of hml
 *
 * Copyright (C) 2022 - Giacomo Bergami
 *
 * hml is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * hml is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with hml. If not, see <http://www.gnu.org/licenses/>.
 */



//
// Created by giacomo on 14/02/2022.
//

#include <hml/hml_formula.h>
#include <hml/LTS.h>
#include <hml/system.h>

#ifndef HML_SEMANTICS_H
#define HML_SEMANTICS_H

/**
 * Implementation of the HennessyMilner Logic's semantics
 * @param s
 * @param qar
 * @param repo
 * @param i
 * @param qset
 * @return
 */
ResultSet semantics(const hml_formula& s,
                    const LTS& qar,
                    std::vector<ResultSet>& repo,
                    size_t i,
                    const ResultSet& qset);


std::vector<ResultSet> solve_system(const std::vector<System>& next, const LTS& qar, size_t i = 0);

/// The same solution as solve_system, by chaotic iteration with a worklist:
/// equation i starts from ∅ (min) or Q (max) and its body is re-evaluated at
/// a state only when the variable changed within the modal depth of its
/// occurrences -- instead of re-evaluating the whole body on every state at
/// every Kleene step.  As the bodies are monotone, the fixpoints are the
/// same; the work is proportional to the changes, not to the number of
/// iterations times the states.  For long runs (a deep LTS) this matters.
std::vector<ResultSet> solve_system_local(const std::vector<System>& next, const LTS& qar);

/// Mutually recursive systems of equations (the modal μ-calculus, as
/// equation systems).  Unlike solve_system, where equation i sees only the
/// solved equations before it and its own variable, here REC(j) is the
/// variable X_j of any equation j, before or after i:
///
///     σ_0 X_0 = φ_0,  σ_1 X_1 = φ_1,  …,  σ_n X_n = φ_n      (σ_i ∈ {min, max})
///
/// The order is the priority of the fixpoints (the first equation is the
/// outermost), as in hierarchical equation systems (Mader 1997): the solution
/// is the nested fixpoint, X_0 outermost.  On a finite LTS it always exists
/// and is computable -- model checking the μ-calculus is decidable.
///
/// The equations are solved by strongly connected components of their
/// dependencies, innermost (the depended-upon) first: a component whose
/// equations all have the same σ is one simultaneous fixpoint (Bekić),
/// computed by a worklist; a component mixing min and max (an alternation)
/// is solved by nested iteration, in the order of its equations.  Systems in
/// which every equation refers only to itself and to earlier ones have the
/// same solution as with solve_system.
std::vector<ResultSet> solve_equations(const std::vector<System>& eqs, const LTS& qar);

/// The same solution, by the definition: nested Kleene iteration over all the
/// equations in order, recomputing the inner ones at every step of an outer
/// one.  Exponential in the number of equations; the reference for tests.
std::vector<ResultSet> solve_equations_naive(const std::vector<System>& eqs, const LTS& qar);

#endif //HML_SEMANTICS_H
