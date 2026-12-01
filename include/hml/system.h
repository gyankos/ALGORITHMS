
/*
 * system.h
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

#ifndef HML_SYSTEM_H
#define HML_SYSTEM_H

#include <hml/hml_formula.h>

enum Sol {
    Sol_MIN,
    Sol_MAX
};

using System = std::pair<Sol, hml_formula>;

// The temporal patterns, as equations for variable i.  `acts` is the set of
// actions the modalities range over: all actions by default (Act(true)), or a
// StringSet, e.g. only the control actions of a program graph whose states
// also carry dataflow facts as self-loops.
System inv(size_t i, const hml_formula& f, const strings& acts = Act(true));   // max X. f ∧ [acts]X
System pos(size_t i, const hml_formula& f, const strings& acts = Act(true));   // min X. f ∨ <acts>X
System even(size_t i, const hml_formula& f, const strings& acts = Act(true));  // min X. f ∨ (<acts>tt ∧ [acts]X)
System safe(size_t i, const hml_formula& f, const strings& acts = Act(true));  // max X. f ∧ ([acts]ff ∨ <acts>X)

#endif //HML_SYSTEM_H
