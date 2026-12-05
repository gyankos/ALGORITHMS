// formallogic -- Christine's definitions checked by Matita's kernel (include/matita/kernel.hpp).
//
// Christine's own type checker is a front end: it elaborates and reports errors as the original
// does, but it is not what is trusted.  Each definition is translated into the terms of the
// Calculus of Inductive Constructions -- de Bruijn indices, inductive types as objects with their
// parameters on the left, `match` with an explicit return type, top-level fixpoints with their
// structural argument -- and the kernel decides.  The translation fills what Christine leaves
// implicit (`Any`: a binder's type, a match's return type, a type argument) from the types around
// it, first-order; what it cannot fill, or cannot express, is refused, not trusted.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <string>
#include <utility>
#include <vector>

#include "christine/christine.hpp"

namespace christine {

struct KernelReport {
    std::size_t checked = 0;                                    ///< definitions the kernel accepted
    std::vector<std::pair<std::string, std::string>> refused;   ///< (name, why): ill-typed (the kernel's verdict)
    std::vector<std::pair<std::string, std::string>> untranslated;  ///< (name, why): what the translation cannot express
    std::size_t objects = 0;                                    ///< kernel objects (with what they use)
};

/// The definitions, inductive types and theorems the module declares (in `env`, after it was
/// compiled), each translated with what it uses and checked by the kernel.
KernelReport kernel_check(const Env& env, const Module& desugared, const std::string& prefix = "");

}  // namespace christine
