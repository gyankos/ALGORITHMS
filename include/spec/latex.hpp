// formallogic -- the compiled system (Multi-CCS, ambients, registers) in LaTeX: spec::LatexView.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <memory>

#include "ambient/architecture.hpp"
#include "spec/spec.hpp"

namespace spec {

std::shared_ptr<const LatexView> latex_view(const amb::arch::Compiled& c);

}  // namespace spec
