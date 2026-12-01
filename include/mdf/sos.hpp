// formallogic -- structural operational (small-step) semantics of the While
// language, as extended with the numeric tower and safe functions, written as
// rules of the COtt engine (include/operational_semantics).
// GNU GPL v3 or later (see COPYING).
//
// The rules are those of Nielson & Nielson, "Semantics with Applications",
// on labelled statements, with values from mdf/numeric.hpp:
//
//   [ass]    ⟨x := a, σ⟩        ⇒ σ[x ↦ A⟦a⟧σ]
//   [skip]   ⟨skip, σ⟩          ⇒ σ
//   [comp¹]  ⟨S1; S2, σ⟩        ⇒ ⟨S1'; S2, σ'⟩   if ⟨S1, σ⟩ ⇒ ⟨S1', σ'⟩
//   [comp²]  ⟨S1; S2, σ⟩        ⇒ ⟨S2, σ'⟩        if ⟨S1, σ⟩ ⇒ σ'
//   [if-tt]  ⟨if b then S1 else S2, σ⟩ ⇒ ⟨S1, σ⟩  if B⟦b⟧σ = tt
//   [if-ff]  ⟨if b then S1 else S2, σ⟩ ⇒ ⟨S2, σ⟩  if B⟦b⟧σ = ff
//   [while]  ⟨while b do S, σ⟩  ⇒ ⟨if b then (S; while b do S) else skip, σ⟩
//
// A loop at label l unfolds into an if and a skip that keep the label l.
// Each step is labelled (Step) by the rule of the axiom at the leaf of its
// derivation, the action performed (as in mdf/program_graph.hpp: x1:=sqrt(x1),
// x2>=x1, !(x2>=x1), skip, while), the label of the block, and the admissibility
// flag of the evaluation: 1 iff every operation evaluated in the step was
// admissible (see mdf/eval.hpp).
#pragma once

#include <optional>
#include <ostream>
#include <string>
#include <vector>

#include <operational_semantics/small_step_semantics.h>
#include <operational_semantics/to_lts.h>

#include "mdf/eval.hpp"
#include "mdf/print.hpp"

namespace mdf::sos {

/// ⟨S, σ⟩, or the final state σ when stm is empty.
struct Config {
    std::optional<IdxStm> stm;
    Store store;
    bool terminal() const noexcept { return !stm.has_value(); }
    friend bool operator==(const Config&, const Config&) = default;
};

/// The label of a transition.
struct Step {
    std::string rule;    ///< ass, skip, if-tt, if-ff, while
    std::string action;  ///< x1:=sqrt(x1), x2>=x1, !(x2>=x1), skip, while
    nat label = 0;       ///< label of the block in the original program
    int admissible = 1;  ///< 1 iff every operation evaluated in this step was admissible
    std::string reason;  ///< why not, when admissible == 0
    friend bool operator==(const Step&, const Step&) = default;
};

}  // namespace mdf::sos

template <> struct std::hash<mdf::sos::Config> {
    std::size_t operator()(const mdf::sos::Config& c) const noexcept {
        std::size_t h = c.stm ? c.stm->hash() : 0x7f4a7c15;
        for (const auto& [x, v] : c.store) h = mdf::detail::hash_mix(mdf::detail::hash_mix(h, x), v.hash());
        return h;
    }
};
template <> struct std::hash<mdf::sos::Step> {
    std::size_t operator()(const mdf::sos::Step& s) const noexcept {
        std::size_t h = std::hash<std::string>{}(s.rule);
        h = mdf::detail::hash_mix(h, std::hash<std::string>{}(s.action));
        h = mdf::detail::hash_mix(h, s.label);
        return mdf::detail::hash_mix(h, static_cast<std::size_t>(s.admissible));
    }
};

namespace mdf::sos {

/// "{x1 = 2, x2 = 3/2}"
std::string store_string(const Store& s);
/// "⟨(⌊1 <- …⌋^0 ;; …), {x1 = 2}⟩" or "{x1 = 2}" for a final state.
std::string config_string(const Config& c);
/// The LTS action of a step: its action, followed by " [inadmissible]" when admissible == 0.
std::string step_action(const Step& s);
inline constexpr const char* INADMISSIBLE_SUFFIX = " [inadmissible]";

std::ostream& operator<<(std::ostream& os, const Config& c);
std::ostream& operator<<(std::ostream& os, const Step& s);

/// The small-step semantics, as COtt rules.
class WhileSemantics : public small_step_semantics<Config, Step> {
public:
    explicit WhileSemantics(MathConfig math = {});
    const MathConfig& math() const noexcept { return math_; }

private:
    MathConfig math_;
};

/// ⟨S, σ⟩ for a program (labelled as in the dataflow analyses).
std::shared_ptr<Config> initial(const Program& p, Store sigma = {});

/// A derivation sequence γ0 ⇒ γ1 ⇒ … (the semantics is deterministic).
struct Derivation {
    std::vector<Config> configs;  ///< γ0, γ1, …
    std::vector<Step> steps;      ///< steps[k]: the label of γk ⇒ γk+1
    bool terminated = false;      ///< the last configuration is final
    int admissible = 1;           ///< every step admissible
};
Derivation derive(const Program& p, Store sigma = {}, nat max_steps = 1000000, MathConfig math = {});

/// The configuration graph from ⟨S, σ⟩ as an HML LTS (at most max_configs configurations).
GraphLTS<Config> configuration_lts(const Program& p, Store sigma = {}, std::size_t max_configs = 100000,
                                   MathConfig math = {});

/// The actions of a GraphLTS that mark inadmissible steps.
StringSet inadmissible_actions(const LTS& lts);

}  // namespace mdf::sos
