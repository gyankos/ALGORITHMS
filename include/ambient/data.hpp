// formallogic -- registers for the ambient calculus: concrete and symbolic
// (Fresh-Register-Automata style) interpretations of the effects.
// GNU GPL v3 or later (see COPYING).
//
// The process term (ambient/calculus.hpp) is the control; data lives in
// registers, which belong to an ambient (the `owner`).  Two interpretations:
//
//  Concrete   configurations (P, ρ, H, k): ρ maps registers to numbers
//             (mdf/numeric.hpp), H is the history of the values read (as in an
//             FRA configuration (q, σ, H)), k the position in the input word.
//             Guards are evaluated (mdf/eval.hpp); an input reads the next value
//             of the word, and fires only if the value meets its mode:
//               any            always                                (FRA: i or i•)
//               local_fresh    not the value of any register         (i•)
//               global_fresh   not in H, nor an initial value        (i⊛)
//             The LTS is finite for a finite input word, but one per word.
//
//  Symbolic   configurations (P, ≡): ≡ is the partition of the defined
//             registers into classes of registers *known* to hold the same
//             value (an FRA keeps names in injective registers; the classes are
//             its registers).  Only equalities matter, as in an FRA, so an input
//             has finitely many outcomes whatever the domain:
//               read x=c   the value of class c                       (FRA: i)
//               read x•    a value in no register                     (i•)
//               read x⊛    a value never seen                         (i⊛)
//             x:=y joins x to the class of y; x:=e (any other e) puts x alone.
//             A guard decided by ≡ (x==y, x<=y, … with x ≡ y) keeps or drops the
//             branch; any other guard labels the transition: an if-then-else is
//             two transitions from one configuration, labelled [b] and [!b].
//             The symbolic LTS is finite for finite-control processes, and
//             over-approximates every concrete run: `abstracts` relates the two.
#pragma once

#include <initializer_list>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include <operational_semantics/small_step_semantics.h>
#include <operational_semantics/to_lts.h>

#include "ambient/calculus.hpp"
#include "mdf/eval.hpp"
#include "mdf/safe_math.hpp"

namespace amb {

struct Register {
    std::string name;        ///< "A.counter"
    std::string owner;       ///< the ambient whose processes may use it
    std::string private_to;  ///< the component it is private to ("" for an ambient variable)
    std::optional<mdf::Number> init;
    bool travels = false;    ///< payload of a messenger ambient (used outside its owner)
    /// the numbers it holds: every value stored into it is converted (mdf::to_machine): a 64-bit
    /// INTEGER, a binary64 DOUBLE, or exact
    mdf::Machine machine = mdf::Machine::exact;
};

class RegisterTable {
public:
    nat add(Register r);
    const Register& operator[](nat x) const { return regs_.at(x); }
    /// the kind of numbers of a register (its initial value converted, as every store will be)
    void machine(nat x, mdf::Machine m);
    std::size_t size() const noexcept { return regs_.size(); }
    std::optional<nat> find(const std::string& name) const;
    Naming naming() const;
    /// The initial store: the registers with an initial value.
    mdf::Store initial_store() const;

private:
    std::vector<Register> regs_;
    std::map<std::string, nat> by_name_;
};

/// An abort (an event "abort:…") ends the whole computation: the successor of
/// a step that raises one is this terminal configuration, so no process is
/// left waiting on a lock or a reply of the aborted one.
Term aborted_term(const std::string& reason);
bool is_aborted(const Term& t);

/// The registers an expression / test reads.
std::set<nat> reads(const Expr& e);
std::set<nat> reads(const BExpr& b);

// --------------------------------------------------------------------------- concrete

/// The input words: an input of a register owned by ambient a reads the word
/// of a, if given (each client brings its own data, so the LTS holds the
/// interleavings of the clients' runs), else the shared word.
struct Inputs {
    std::vector<mdf::Number> shared;
    std::map<std::string, std::vector<mdf::Number>> by_ambient;
    Inputs() = default;
    Inputs(std::vector<mdf::Number> w) : shared(std::move(w)) {}  // NOLINT: a word is shared inputs
    Inputs(std::initializer_list<mdf::Number> w) : shared(w) {}
    /// The word of ambient a (or the shared one) and its length.
    const std::vector<mdf::Number>& word(const std::string& ambient) const {
        auto it = by_ambient.find(ambient);
        return it == by_ambient.end() ? shared : it->second;
    }
};

struct Concrete {
    Term term;
    mdf::Store store;
    std::set<mdf::Number> history;
    std::size_t next_input = 0;                    ///< in the shared word
    std::map<std::string, std::size_t> cursors;    ///< in the words of the ambients
    std::string key;
    friend bool operator==(const Concrete& a, const Concrete& b) noexcept { return a.key == b.key; }
};

struct DataStep {
    Step step;
    std::string action;  ///< the LTS action: the step and its effects, as performed
    int admissible = 1;  ///< every operation evaluated in the step was admissible (mdf/eval.hpp)
    std::string reason;
    friend bool operator==(const DataStep& a, const DataStep& b) noexcept { return a.action == b.action; }
};

}  // namespace amb

template <> struct std::hash<amb::Concrete> {
    std::size_t operator()(const amb::Concrete& c) const noexcept { return std::hash<std::string>{}(c.key); }
};
template <> struct std::hash<amb::DataStep> {
    std::size_t operator()(const amb::DataStep& s) const noexcept { return std::hash<std::string>{}(s.action); }
};

namespace amb {

std::string show(const Concrete& c, const RegisterTable& regs);

Concrete initial_concrete(const P& p, const Defs& defs, const RegisterTable& regs);

class ConcreteSemantics : public small_step_semantics<Concrete, DataStep> {
public:
    ConcreteSemantics(Defs defs, RegisterTable regs, Inputs inputs, mdf::MathConfig math = {}, Options opt = {});
};

/// (opt: the calculus's reductions -- with private_registers, the confluence of private steps)
GraphLTS<Concrete> concrete_lts(const P& p, const Defs& defs, const RegisterTable& regs, Inputs inputs,
                                std::size_t max_states = 100000, mdf::MathConfig math = {}, Options opt = {});

// --------------------------------------------------------------------------- symbolic

struct Symbolic {
    Term term;
    std::vector<long> cls;  ///< cls[x]: -1 if x is undefined, else the least register of its class
    std::string key;
    friend bool operator==(const Symbolic& a, const Symbolic& b) noexcept { return a.key == b.key; }
};

}  // namespace amb

template <> struct std::hash<amb::Symbolic> {
    std::size_t operator()(const amb::Symbolic& c) const noexcept { return std::hash<std::string>{}(c.key); }
};

namespace amb {

std::string show(const Symbolic& c, const RegisterTable& regs);

Symbolic initial_symbolic(const P& p, const Defs& defs, const RegisterTable& regs);

/// The truth of b when it is decided by the equalities of cls (nullopt: unknown).
std::optional<bool> decide(const BExpr& b, const std::vector<long>& cls);

class SymbolicSemantics : public small_step_semantics<Symbolic, DataStep> {
public:
    SymbolicSemantics(Defs defs, RegisterTable regs, Options opt = {});
};

GraphLTS<Symbolic> symbolic_lts(const P& p, const Defs& defs, const RegisterTable& regs,
                                std::size_t max_states = 100000, Options opt = {});

/// γ: the concrete configuration c is described by s (same term, same defined
/// registers, and registers in one class hold equal values).
bool abstracts(const Symbolic& s, const Concrete& c);

/// One successor of each kind: the symbolic successors of s (for checking simulations).
std::vector<std::pair<DataStep, Symbolic>> symbolic_steps(const Symbolic& s, const Defs& defs, const RegisterTable& regs, const Options& opt = {});
std::vector<std::pair<DataStep, Concrete>> concrete_steps(const Concrete& c, const Defs& defs, const RegisterTable& regs,
                                                          const Inputs& inputs, const mdf::MathConfig& math = {}, const Options& opt = {});

}  // namespace amb
