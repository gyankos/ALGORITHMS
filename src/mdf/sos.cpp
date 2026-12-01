// formallogic -- small-step semantics of the extended While language on COtt.
// GNU GPL v3 or later (see COPYING).
#include "mdf/sos.hpp"

#include <sstream>
#include <stdexcept>

namespace mdf::sos {

using Result = std::vector<std::pair<Step, std::shared_ptr<Config>>>;
using Rec = language_semantics<Config, Step, Config>;

std::string store_string(const Store& s) {
    std::string out = "{";
    bool first = true;
    for (const auto& [x, v] : s) {
        out += (first ? "x" : ", x") + std::to_string(x) + " = " + v.to_string();
        first = false;
    }
    return out + "}";
}

std::string config_string(const Config& c) {
    if (c.terminal()) return store_string(c.store);
    return "⟨" + show(*c.stm) + ", " + store_string(c.store) + "⟩";
}

std::string step_action(const Step& s) { return s.admissible ? s.action : s.action + INADMISSIBLE_SUFFIX; }

std::ostream& operator<<(std::ostream& os, const Config& c) { return os << config_string(c); }
std::ostream& operator<<(std::ostream& os, const Step& s) {
    os << '[' << s.rule << "]^" << s.label << ' ' << s.action;
    if (!s.admissible) os << "  (inadmissible: " << s.reason << ')';
    return os;
}

namespace {

std::shared_ptr<Config> make(std::optional<IdxStm> s, Store sigma) {
    return std::make_shared<Config>(Config{std::move(s), std::move(sigma)});
}

template <class Alt>
const Alt* node_of(const std::shared_ptr<Config>& c) {
    return (c && c->stm) ? std::get_if<Alt>(&c->stm->node()) : nullptr;
}

}  // namespace

WhileSemantics::WhileSemantics(MathConfig math) : math_(math) {
    const MathConfig cfg = math_;  // captured by value: the rules stay valid if the object is copied

    // [ass]
    add_rule([](const std::shared_ptr<Config>& c) { return node_of<IdxStm::Assign>(c) != nullptr; },
             [cfg](Rec*, const std::shared_ptr<Config>& c) {
                 const auto& a = *node_of<IdxStm::Assign>(c);
                 const Safe v = eval(a.value, c->store, cfg);
                 Store sigma = c->store;
                 sigma[a.var] = v.value;
                 Step s{"ass", "x" + std::to_string(a.var) + ":=" + to_source(a.value), a.label, v.admissible, v.reason};
                 return Result{{s, make(std::nullopt, std::move(sigma))}};
             });

    // [skip]
    add_rule([](const std::shared_ptr<Config>& c) { return node_of<IdxStm::Skip>(c) != nullptr; },
             [](Rec*, const std::shared_ptr<Config>& c) {
                 Step s{"skip", "skip", node_of<IdxStm::Skip>(c)->label, 1, {}};
                 return Result{{s, make(std::nullopt, c->store)}};
             });

    // [comp¹] / [comp²]: one step of S1, labelled by that step
    add_rule([](const std::shared_ptr<Config>& c) { return node_of<IdxStm::Concat>(c) != nullptr; },
             [](Rec* rec, const std::shared_ptr<Config>& c) {
                 const auto& k = *node_of<IdxStm::Concat>(c);
                 Result out;
                 for (auto& [step, next] : (*rec)(make(k.first, c->store))) {
                     if (next->terminal())
                         out.emplace_back(step, make(k.second, next->store));  // [comp²]
                     else
                         out.emplace_back(step, make(IdxStm(IdxStm::Concat{*next->stm, k.second}), next->store));  // [comp¹]
                 }
                 return out;
             });

    // [if-tt] / [if-ff]
    add_rule([](const std::shared_ptr<Config>& c) { return node_of<IdxStm::Ifte>(c) != nullptr; },
             [cfg](Rec*, const std::shared_ptr<Config>& c) {
                 const auto& i = *node_of<IdxStm::Ifte>(c);
                 const SafeBool b = eval(i.cond, c->store, cfg);
                 const std::string cond = to_source(i.cond);
                 Step s{b.value ? "if-tt" : "if-ff", b.value ? cond : "!(" + cond + ")", i.label, b.admissible, b.reason};
                 return Result{{s, make(b.value ? i.then_branch : i.else_branch, c->store)}};
             });

    // [while]: ⟨while b do S, σ⟩ ⇒ ⟨if b then (S; while b do S) else skip, σ⟩
    add_rule([](const std::shared_ptr<Config>& c) { return node_of<IdxStm::While>(c) != nullptr; },
             [](Rec*, const std::shared_ptr<Config>& c) {
                 const auto& w = *node_of<IdxStm::While>(c);
                 IdxStm unfolded(IdxStm::Ifte{w.label, w.cond, IdxStm(IdxStm::Concat{w.body, *c->stm}),
                                              IdxStm(IdxStm::Skip{w.label})});
                 Step s{"while", "while", w.label, 1, {}};
                 return Result{{s, make(std::move(unfolded), c->store)}};
             });
    // A final configuration σ matches no rule: it has no transitions.
}

std::shared_ptr<Config> initial(const Program& p, Store sigma) { return make(p.labelled(), std::move(sigma)); }

Derivation derive(const Program& p, Store sigma, nat max_steps, MathConfig math) {
    WhileSemantics sem(math);
    Derivation d;
    auto cur = initial(p, std::move(sigma));
    d.configs.push_back(*cur);
    for (nat k = 0; k < max_steps; ++k) {
        if (cur->terminal()) break;
        auto next = sem(cur);
        if (next.size() != 1) throw std::logic_error("While semantics: expected exactly one step");
        d.steps.push_back(next[0].first);
        if (!next[0].first.admissible) d.admissible = 0;
        cur = next[0].second;
        d.configs.push_back(*cur);
    }
    d.terminated = cur->terminal();
    return d;
}

GraphLTS<Config> configuration_lts(const Program& p, Store sigma, std::size_t max_configs, MathConfig math) {
    WhileSemantics sem(math);
    return small_step_to_lts(sem, initial(p, std::move(sigma)), step_action, config_string, max_configs);
}

StringSet inadmissible_actions(const LTS& lts) {
    StringSet out;
    const std::string suffix = INADMISSIBLE_SUFFIX;
    for (const std::string& a : lts.A)
        if (a.size() >= suffix.size() && a.compare(a.size() - suffix.size(), suffix.size(), suffix) == 0) out.insert(a);
    return out;
}

}  // namespace mdf::sos
