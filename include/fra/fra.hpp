// formallogic -- Fresh Register Automata.
// GNU GPL v3 or later (see COPYING).
//
// N. Tzevelekos, "Fresh-Register Automata", POPL 2011 (Definitions 1, 2, 7).
//
// An FRA of n registers is A = ⟨Q, q0, σ0, δ, F⟩ where
//   σ0 : [n] ⇀ 𝔸 is an injective partial map (an empty register holds ♯),
//   δ ⊆ Q × (ℂ ∪ {i, i•, i⊛ | i ∈ [n]}) × Q,
// over a finite set ℂ of constants and the infinite set 𝔸 of names.
//
// Configurations are (q, σ, H) with H ⊆fin 𝔸 the history; the initial
// configuration is (q0, σ0, ∅), and for (q, ℓ, q') ∈ δ:
//   ℓ ∈ ℂ:                          (q, σ, H) --ℓ--> (q', σ, H)
//   ℓ = i,  σ(i) = a:               (q, σ, H) --a--> (q', σ, H ∪ {a})
//   ℓ = i•, a ∉ img(σ):             (q, σ, H) --a--> (q', σ[i↦a], H ∪ {a})   (locally fresh)
//   ℓ = i⊛, a ∉ H ∪ img(σ0):        (q, σ, H) --a--> (q', σ[i↦a], H ∪ {a})   (globally fresh)
// L(A) = { w | (q0, σ0, ∅) --w-->* (q, σ, H), q ∈ F }.
//
// Besides the concrete semantics, this header offers what the rest of the
// library relies on to keep LTSs finite over the infinite domain 𝔸:
//   * symbolic configurations (q, dom σ): an input is either one of the names
//     in the registers, or fresh, so each state has finitely many symbolic
//     successors, whatever 𝔸 is; emptiness of L(A) is reachability there;
//   * words up to name permutation (Proposition 6): `accepted_words` lists one
//     representative per orbit, using as fresh name the least name not yet used.
#pragma once

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <ostream>
#include <set>
#include <string>
#include <variant>
#include <vector>

namespace fra {

using Name = std::uint64_t;     ///< an element of 𝔸
using Constant = std::string;   ///< an element of ℂ
using State = std::size_t;
using Reg = std::size_t;        ///< a register index, 0-based (the paper's 1-based i is i-1 here)

/// σ : [n] ⇀ 𝔸, injective. nullopt is ♯.
using Registers = std::vector<std::optional<Name>>;

struct Label {
    enum class Kind { constant, known, local_fresh, global_fresh };
    Kind kind = Kind::constant;
    Reg reg = 0;
    Constant constant;

    static Label c(Constant k) { return {Kind::constant, 0, std::move(k)}; }
    static Label known(Reg i) { return {Kind::known, i, {}}; }
    static Label local(Reg i) { return {Kind::local_fresh, i, {}}; }   ///< i•
    static Label global(Reg i) { return {Kind::global_fresh, i, {}}; } ///< i⊛
    friend bool operator==(const Label&, const Label&) = default;
    friend auto operator<=>(const Label&, const Label&) = default;
};
/// "a", "1", "1•", "1⊛" (registers printed 1-based, as in the paper).
std::string to_string(const Label& l);

struct Transition {
    State from;
    Label label;
    State to;
};

/// A letter of a word: a constant or a name.
using Letter = std::variant<Constant, Name>;
using Word = std::vector<Letter>;
std::string to_string(const Word& w);

struct Automaton {
    std::size_t registers = 0;
    std::size_t states = 1;
    State initial = 0;
    Registers sigma0;          ///< size == registers (filled with nullopt if left empty)
    std::vector<Transition> delta;
    std::set<State> final;

    /// Throws std::invalid_argument if σ0 is not injective, or an index is out of range.
    void validate() const;
    /// σ0, padded to `registers` entries.
    Registers initial_registers() const;
};

struct Configuration {
    State q = 0;
    Registers sigma;
    std::set<Name> history;
    friend bool operator==(const Configuration&, const Configuration&) = default;
    friend auto operator<=>(const Configuration&, const Configuration&) = default;
};
std::string to_string(const Configuration& c);

/// (q0, σ0, ∅)
Configuration initial_configuration(const Automaton& a);

/// The configurations reached from c by reading the letter x (Definition 2).
std::vector<Configuration> step(const Automaton& a, const Configuration& c, const Letter& x);

/// w ∈ L(A)
bool accepts(const Automaton& a, const Word& w);

// --------------------------------------------------------------------------- symbolic view

/// (q, dom σ): what decides which transitions can fire, whatever the names are.
struct SymbolicConfiguration {
    State q = 0;
    std::vector<bool> filled;
    friend bool operator==(const SymbolicConfiguration&, const SymbolicConfiguration&) = default;
    friend auto operator<=>(const SymbolicConfiguration&, const SymbolicConfiguration&) = default;
};

/// The finite graph of symbolic configurations reachable from (q0, dom σ0):
/// a transition ℓ is enabled iff ℓ is a constant, a fresh label, or a known
/// label i with i filled; i•, i⊛ fill i.  Every symbolic path is the image of
/// a concrete run, since 𝔸 is infinite (there is always a fresh name).
struct SymbolicGraph {
    std::vector<SymbolicConfiguration> nodes;  ///< nodes[0] is the initial one
    std::vector<std::tuple<std::size_t, Label, std::size_t>> edges;
};
SymbolicGraph symbolic_graph(const Automaton& a);

/// L(A) = ∅ ?  (decidable: reachability of a final state in the symbolic graph)
bool empty(const Automaton& a);
/// A shortest word of L(A), if any (fresh names chosen as the least unused).
std::optional<Word> witness(const Automaton& a);

/// The words of L(A) of length ≤ max_length, one per orbit under the
/// permutations of 𝔸 that fix img(σ0) (Proposition 6): names are drawn from
/// img(σ0), the names already read, and the least name never used so far.
std::set<Word> accepted_words(const Automaton& a, std::size_t max_length);

/// The least name not in `used`.
Name least_fresh(const std::set<Name>& used);

}  // namespace fra
