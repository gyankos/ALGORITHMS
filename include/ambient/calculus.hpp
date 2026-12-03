// formallogic -- reduction semantics of finite-control mobile ambients with
// Multi-CCS synchronisation, as a COtt small-step semantics (see process.hpp).
// GNU GPL v3 or later (see COPYING).
//
// Labels of Multi-CCS transitions are sequences σ of items: a channel output
// a!(e⃗), a channel input a?(x⃗), or an effect on registers.  σ is τ when it has
// no channel item (effects are not observable actions: τ-moves are never added
// to a sequence, S-Pref1/2, but an effect performed inside a transaction stays
// in it, in order).
//
// Sync(σ1, σ2, σ): σ is a merge of σ1 and σ2 that keeps the order of each and
// cancels at least one pair a!(e⃗) / a?(x⃗) of the same arity, which leaves the
// effect x⃗ := e⃗ in its place (Table 2.3 of Moschese's thesis, with values).
//
// A reduction of a term is
//   Com   a complete (τ) Multi-CCS transition of the elements directly inside
//         one ambient, or of the top level (one or more participants);
//   In / Out / Open   an ambient reduction;
// at any depth.  Each carries the effects it performs, which ambient/data.hpp
// interprets.  With Options::closed = false, visible transitions of the top
// level (an open system talking to its environment) are kept too.
#pragma once

#include <operational_semantics/small_step_semantics.h>
#include <operational_semantics/to_lts.h>

#include "ambient/process.hpp"

namespace amb {

struct Item {
    /// synced: the trace of a synchronisation on `chan` (neither an action nor an
    /// effect: it only names the channel in the label, e.g. "τ⟨call:S.f⟩")
    enum class Kind { send, recv, effect, synced };
    Kind kind = Kind::effect;
    std::string chan;
    std::vector<Expr> args;
    std::vector<nat> params;
    std::optional<Effect> eff;
};
using Seq = std::vector<Item>;

bool visible(const Seq& s);
/// "τ", "a!(x1) b?", "τ{x1:=2}" (effects in braces).
std::string show(const Seq& s, const Naming& names = {});

/// All σ with Sync(a, b, σ).
std::vector<Seq> sync(const Seq& a, const Seq& b);

/// The Multi-CCS transitions of one active element (a prefix or a choice),
/// with its continuation (not normalised).  Capabilities have none.
std::vector<std::pair<Seq, P>> element_moves(const P& e, const Defs& defs);

/// The Multi-CCS transitions of a parallel composition of active elements,
/// including synchronisations among any number of them.
struct LevelMove {
    Seq seq;
    std::vector<std::size_t> participants;  ///< sorted
    std::vector<P> result;                  ///< the new elements (not normalised)
};
std::vector<LevelMove> level_moves(const std::vector<P>& level, const Defs& defs);

/// The label of a reduction.
struct Step {
    std::string rule;    ///< Com, In, Out, Open (Vis for a visible top-level move)
    std::string where;   ///< path of the enclosing ambients, "" for the top level
    std::string text;    ///< "τ", "n in m", "n out m", "open n", or the visible sequence
    std::vector<Effect> effects;
    Seq seq;             ///< the visible items (rule Vis only)
    std::string key;     ///< canonical text: identifies the step
    /// Com: one participant, a plain prefix (not a choice), no channel item -- a process's own step
    bool alone = false;
    /// Com with one participant whose element is local (Options::private_registers): every alternative
    /// of it, strong prefixes followed, is τ or an effect on private registers; `who` names the element
    bool local = false;
    std::string who;
    friend bool operator==(const Step& a, const Step& b) noexcept { return a.key == b.key; }
};

struct Options {
    bool closed = true;  ///< only reductions (no visible top-level moves)
    /// Confluence reduction.  The moves (in, out, open) of the ambients whose
    /// names start with one of these prefixes are invisible (no effect) and
    /// confluent: only that ambient moves, and nothing else can interfere with
    /// it.  So when such a move is enabled, it is the only step taken: the
    /// interleavings of those moves with the other steps are dropped, every
    /// observable behaviour stays (effects and their interleavings, aborts,
    /// deadlocks, final configurations).  The compiler's messengers are named
    /// rq#k and rt#k.  Empty: every interleaving.
    std::vector<std::string> confluent_prefixes{"rq#", "rt#"};
    /// Confluence of private steps.  private_registers[x]: register x belongs to one process (a
    /// component serves one invocation at a time) and no property reads it.  A process's own step
    /// (Step::alone) whose effects are all assignments to private registers from private registers
    /// commutes with every other step -- no other process reads or writes those registers, and a
    /// plain prefix cannot be disabled -- and is invisible to the properties: when one is enabled it
    /// is the only step taken (an ample set of one).  Tests (guards, in choices), synchronisations,
    /// events and the shared registers are never reduced, so every loop passes through a fully
    /// expanded state (the cycle proviso) and every interleaving of accesses to shared registers --
    /// every race -- stays.  Empty: no such reduction.
    std::vector<bool> private_registers;
    /// With private_registers: also a process's local choices (tests on private registers, its own
    /// input reads) -- all of its enabled alternatives form the ample set.  Sound when every loop
    /// terminates (the cycle proviso: no cycle of reduced steps), e.g. every function's cost bounded.
    bool reduce_local_choices = false;
    /// The texts the logic observes (the formulas): an event not named there, and not an abort, is
    /// invisible, so a step raising it can be local too
    std::string observed;
    /// Synchronisations on these channels (the compiler's go#k: a messenger handing its reply to the
    /// one caller waiting for it) involve one fixed pair of processes: with private effects only,
    /// such a step commutes with everything else and is the only one taken
    std::vector<std::string> confluent_channels{"go#"};
    /// Exclusive registers: lock_of["unlock:x"] = x, for a register every access to which is made
    /// holding its lock (the compiler locks a location variable around each statement using it).  In
    /// a state where a lock process waits on its unlock channel the lock is held, and only its holder
    /// can access the register until it releases it: the register is private there, to its holder
    /// (a step on it commutes with every step of the others, which cannot touch it before the unlock).
    /// Its unobserved registers only (as private_registers); with private_registers non-empty.
    std::map<std::string, nat> lock_of;
};

/// The reductions of a term.
std::vector<std::pair<Step, Term>> reductions(const Term& t, const Defs& defs, Options opt = {});

/// "A/B: open rq | x:=2" -- the LTS action of a step.
std::string step_action(const Step& s, const Naming& names = {});

}  // namespace amb

template <> struct std::hash<amb::Step> {
    std::size_t operator()(const amb::Step& s) const noexcept { return std::hash<std::string>{}(s.key); }
};

namespace amb {

/// The calculus as a COtt small-step semantics over normal forms.
class AmbientSemantics : public small_step_semantics<Term, Step> {
public:
    explicit AmbientSemantics(Defs defs, Options opt = {});
    const Defs& defs() const noexcept { return defs_; }

private:
    Defs defs_;
    Options opt_;
};

/// The LTS of p (at most max_states terms), states named by their normal form.
GraphLTS<Term> process_lts(const P& p, const Defs& defs, std::size_t max_states = 100000, Options opt = {},
                           const Naming& names = {});

}  // namespace amb
