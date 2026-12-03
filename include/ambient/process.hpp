// formallogic -- finite-control mobile ambients with Multi-CCS synchronisation:
// syntax, structural congruence (normal form) and the finite-control check.
// GNU GPL v3 or later (see COPYING).
//
// The calculus joins three ingredients:
//
//  * Mobile ambients (Cardelli & Gordon), as in "Finite-Control Mobile
//    Ambients" (Charatonik, Gordon, Talbot, ESOP 2002): ambients n[P] and the
//    capabilities in n, out n, open n, with the reductions
//        n[in m.P | Q] | m[R]      →  m[n[P | Q] | R]          (In)
//        m[n[out m.P | Q] | R]     →  n[P | Q] | m[R]          (Out)
//        open n.P | n[Q]           →  P | Q                    (Open)
//    and P → P' ⇒ n[P] → n[P'], (νa)P → (νa)P', P | Q → P' | Q.
//
//  * Multi-CCS (Gorrieri & Versari; the SOS of Moschese's thesis): channel
//    actions a? / a! (a and ā), τ, and *strong prefixes* ⌊α⌋.P, whose
//    transitions are atomic sequences of actions:
//        (S-Pref1) P →σ P'           ⇒ ⌊τ⌋.P →σ P'
//        (S-Pref2) P →τ P'           ⇒ ⌊α⌋.P →α P'
//        (S-Pref3) P →σ P', σ ≠ τ    ⇒ ⌊α⌋.P →ασ P'
//        (S-Com)   P →σ1 P', Q →σ2 Q', Sync(σ1, σ2, σ) ⇒ P | Q →σ P' | Q'
//        (S-Res)   P →σ P', a ∉ n(σ) ⇒ (νa)P →σ (νa)P'
//    Sync merges the two sequences, keeping their order, and cancels at least
//    one complementary pair (Table 2.3 of the thesis).  Communication is local
//    to an ambient, as in the ambient calculus: only processes directly inside
//    the same ambient synchronise, and a step of n[P] is a complete (τ) step
//    of P.  ⌊lock_x!⌋.⌊lock_y!⌋.P acquires two locks in one step: this is how
//    mutual exclusion is obtained without deadlocks on lock order.
//
//  * Data, kept out of the names: channel actions carry values (a!(e1,…,en),
//    a?(x1,…,xn)) and prefixes may be *effects* on registers: a guard [b], an
//    assignment x:=e, an input of x (FRA-style: any value, a locally fresh one
//    x•, or a globally fresh one x⊛; see fra/fra.hpp) and an observable event.
//    Registers are interpreted by ambient/data.hpp: concretely (values from
//    mdf/numeric.hpp) or symbolically (equalities only), so that the LTS stays
//    finite over infinite domains.  A synchronisation a!(e) / a?(x) becomes
//    the effect x:=e: values travel by message passing, names do not.
//
// Recursion is by process constants K (a Defs table), which must be guarded.
//
// Finite control.  The ESOP 2002 paper bounds, by a type system, the number
// of active ambients and outputs, so that a typable process has finitely many
// derivatives.  `finite_control` checks a sufficient syntactic discipline of
// the same kind (it is not that type system): recursive calls (calls within a
// strongly connected component of the constant call graph) must be guarded,
// may not occur under a parallel composition, and may occur inside an
// ambient n[…] only when n is *transient* (some open n exists), so that each
// recursion keeps a single live copy.  It also returns a bound on the active
// ambients.  The exploration of the LTS has a size bound anyway.
#pragma once

#include <cstddef>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>
#include <functional>

#include "mdf/syntax.hpp"

namespace amb {

using mdf::BExpr;
using mdf::Expr;
using mdf::nat;

/// How an input chooses its value, after the transitions of an FRA (fra/fra.hpp):
/// any value (equal to a register, i, or fresh), a value not in the registers
/// (i•), or a value never seen before in the run (i⊛).
enum class InputMode { any, local_fresh, global_fresh };

struct Effect {
    enum class Kind { guard, assign, input, event };
    Kind kind = Kind::event;
    std::optional<BExpr> cond;  ///< guard
    nat reg = 0;                ///< assign, input
    std::optional<Expr> value;  ///< assign
    InputMode mode = InputMode::any;
    std::string event;          ///< event

    static Effect guard(BExpr b) { Effect e; e.kind = Kind::guard; e.cond = std::move(b); return e; }
    static Effect assign(nat x, Expr v) { Effect e; e.kind = Kind::assign; e.reg = x; e.value = std::move(v); return e; }
    static Effect input(nat x, InputMode m = InputMode::any) { Effect e; e.kind = Kind::input; e.reg = x; e.mode = m; return e; }
    static Effect event_(std::string name) { Effect e; e.kind = Kind::event; e.event = std::move(name); return e; }
};

struct Action {
    enum class Kind { tau, send, recv, in, out, open, effect };
    Kind kind = Kind::tau;
    std::string name;            ///< channel or ambient
    std::vector<Expr> args;      ///< send
    std::vector<nat> params;     ///< recv
    std::optional<Effect> effect;
    /// where it was compiled from (the statement's line, its function "C.f"; 0, "" if none) -- not
    /// part of the action's identity
    int line = 0;
    std::string origin;

    bool capability() const noexcept { return kind == Kind::in || kind == Kind::out || kind == Kind::open; }
};

/// The source position of the actions created from now on (the compiler sets it per statement)
struct Origin {
    int line = 0;
    std::string where;
};
Origin& current_origin();
/// Sets the current origin for its lifetime (a statement with a line), then restores it
struct OriginScope {
    Origin saved;
    OriginScope(int line, const std::string& where) : saved(current_origin()) {
        if (line > 0) current_origin() = {line, where};
    }
    ~OriginScope() { current_origin() = saved; }
};

Action tau();
Action send(std::string chan, std::vector<Expr> args = {});   ///< chan!(args)   (ā)
Action recv(std::string chan, std::vector<nat> params = {});  ///< chan?(params) (a)
Action in(std::string n);
Action out(std::string n);
Action open(std::string n);
Action effect(Effect e);
Action guard(BExpr b);
Action assign(nat x, Expr v);
Action input(nat x, InputMode m = InputMode::any);
Action event(std::string name);

/// Register names for printing: x3 ↦ "A.counter".  Default: "x3".
using Naming = std::function<std::string(nat)>;
std::string show(const Expr& e, const Naming& names = {});
std::string show(const BExpr& b, const Naming& names = {});
std::string show(const Effect& e, const Naming& names = {});
std::string show(const Action& a, const Naming& names = {});

class Proc;
using P = std::shared_ptr<const Proc>;

/// A process.  Immutable; identified by its canonical text `key()`.
class Proc {
public:
    enum class Kind { nil, prefix, amb, par, sum, res, constant };
    Kind kind() const noexcept { return kind_; }
    const Action& action() const noexcept { return act_; }  ///< prefix
    bool strong() const noexcept { return strong_; }        ///< prefix: ⌊α⌋.P
    const std::string& name() const noexcept { return name_; }  ///< amb, res, constant
    const std::vector<P>& kids() const noexcept { return kids_; }
    const P& body() const { return kids_.at(0); }           ///< prefix, amb, res
    const std::string& key() const noexcept { return key_; }
    std::size_t hash() const noexcept { return hash_; }

    static P make(Kind k, Action a, bool strong, std::string name, std::vector<P> kids);

private:
    Kind kind_ = Kind::nil;
    Action act_;
    bool strong_ = false;
    std::string name_;
    std::vector<P> kids_;
    std::string key_;
    std::size_t hash_ = 0;
};

P nil();
P pre(Action a, P cont);                ///< α.P
P strong(Action a, P cont);             ///< ⌊α⌋.P  (Multi-CCS strong prefix)
P ambient(std::string n, P body);       ///< n[P]
P par(std::vector<P> ps);               ///< P1 | … | Pn
P sum(std::vector<P> ps);               ///< P1 + … + Pn (guarded choice)
P res(std::string a, P body);           ///< (νa)P
P constant(std::string k);              ///< K
/// α1.α2.….αn.P
P seq(std::vector<Action> as, P cont);

using Defs = std::map<std::string, P>;

/// The process, with registers named by `names`.
std::string show(const P& p, const Naming& names = {});

/// Free names (channels and ambients) of p; constants are looked up in defs.
std::set<std::string> free_names(const P& p, const Defs& defs);

// --------------------------------------------------------------------------- normal form

/// A process up to structural congruence: (ν nus) (e1 | … | ek), where every
/// restriction that is not under a prefix has been pulled to the top, every
/// active constant unfolded, and each ei is a prefix, a choice, or an
/// ambient whose body is again a parallel composition (a `par` process) of
/// such elements.  Elements are sorted by key; unused restrictions dropped.
struct Term {
    std::vector<std::string> nus;
    std::vector<P> level;
    std::string key;  ///< canonical text
    friend bool operator==(const Term& a, const Term& b) noexcept { return a.key == b.key; }
};

/// Normalise p (throws std::invalid_argument on unguarded recursion, on an
/// unknown constant, or on a choice with a non-guarded branch).
Term normalize(const P& p, const Defs& defs);
/// Normalise the parallel composition of `level` (whose elements may be any
/// process) under the restrictions `nus`.
Term normalize(const std::vector<std::string>& nus, const std::vector<P>& level, const Defs& defs);
/// The process of a term: (ν nus)(e1 | … | ek).
P to_process(const Term& t);
std::string show(const Term& t, const Naming& names = {});

/// Active elements of p (no restriction may become active: those are
/// returned in `nus`, renamed apart from `taken`).
std::vector<P> active_elements(const P& p, const Defs& defs, std::vector<std::string>& nus,
                               std::set<std::string>& taken);

// --------------------------------------------------------------------------- finite control

struct FiniteControl {
    bool ok = true;
    std::vector<std::string> problems;  ///< why not, when !ok
    std::size_t ambient_bound = 0;      ///< bound on the simultaneously active ambients (when ok)
    std::set<std::string> transient;    ///< names n with some open n
};
/// Check the finite-control discipline described at the top of this file on
/// p and on every constant reachable from it.
FiniteControl finite_control(const P& p, const Defs& defs);

}  // namespace amb

template <> struct std::hash<amb::Term> {
    std::size_t operator()(const amb::Term& t) const noexcept { return std::hash<std::string>{}(t.key); }
};
