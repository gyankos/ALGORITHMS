// formallogic -- components of While functions, deployed in ambients, compiled
// to finite-control mobile ambients with Multi-CCS synchronisation and
// FRA-style registers.
// GNU GPL v3 or later (see COPYING).
//
// The architecture (after Wright#, Chondamrongkul, Sun & Warren, SEKE 2019:
// components with ports, connectors with roles, attachments):
//
//  * Locations are ambients.  Each owns its variables: only the functions of
//    the components deployed there read or write them.  Values leave a
//    location only by message passing, as arguments and results of calls.
//  * A component lives in one location and offers functions (its ports).  It
//    is a single process serving one invocation at a time:
//        Srv_C = Σ_f  call_C_f?(params_f) . body_f . ret_C_f!(result_f) . Srv_C
//    so two functions of one component never run concurrently.  A function
//    may call functions of the same component (inlined, since the component
//    is busy serving the caller) or of other components; recursion, direct or
//    mutual, is rejected.
//  * Connectors are compiled from the calls (the roles caller/callee):
//      - same location: a local Multi-CCS handshake on call_D_g / ret_D_g;
//      - other location: an RPC by mobile ambients.  The caller computes the
//        arguments, puts them in the payload registers of a messenger
//            rq_k[ out L . in M . call_D_g!(payload) . ret_D_g?(r) .
//                  rt_k[ out M . in L . go_k? . x:=r . continuation ] ]
//        which the callee's location opens (open rq_k), and whose reply rt_k
//        the caller's location opens (open rt_k . go_k!).  The continuation of
//        the caller travels with the messenger: the caller is blocked.
//  * Clients (the environment) live in ambients of their own and invoke one
//    function with inputs read FRA-style (any value, locally or globally fresh).
//
// Each function is a While statement (mdf::Stm, or the extension below with
// calls and atomic blocks) with an API contract, from the interval domain of
// mdf/contract.hpp: input intervals for its parameters, an output interval for
// its result, and optional bounds on internal variables.  A location variable
// may carry an invariant, which every function writing it must maintain.
//
// Race conditions can only arise inside a location: two functions of
// *different* components deployed in the same location that access the same
// location variable, one of them writing it.  `races()` lists them.  They are
// prevented by locks: a lock process per variable,
//        Lock_v = lock_v? . unlock_v? . Lock_v
// and an atomic region acquires all its locks in one Multi-CCS transaction
//        ⌊lock_v1!⌋ . ⌊lock_v2!⌋ . … . lock_vn! . body . unlock_v1! . … . unlock_vn!
// so there is no deadlock on lock order.  Atomic regions are declared by the
// programmer (atomic { … }), or inserted by SyncPolicy::automatic around each
// maximal call-free run of statements that touches a racy variable.
//
// Verification (`verify`) is modular, assume-guarantee: each function is
// reduced to a plain While program and checked by mdf::absint::verify:
//   * its parameters are inputs, in their input intervals;
//   * the location variables it reads are inputs within their invariants, and
//     the ones that another component of the location writes are re-read
//     within their invariants before every statement outside atomic regions
//     (interference);
//   * a call x := D.g(e⃗) checks each argument against g's input interval (an
//     obligation) and gives x any value of g's output interval;
//   * the result must lie in the output interval, the bounded internal
//     variables and the written location variables in their bounds.
// The compiled system then checks at run time only what was not proven
// (Monitoring::unproven): a call whose arguments are not guaranteed is refused,
// and the computation aborts (event @abort:…) instead of running outside the
// contract; clients always check the inputs they pass.
#pragma once

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "ambient/cost.hpp"
#include "ambient/data.hpp"
#include "mdf/contract.hpp"
#include "mdf/print.hpp"
#include "mdf/program.hpp"
#include <functional>
#include <memory>

namespace amb::arch {

using mdf::absint::InputSpec;
using mdf::absint::Interval;

/// A While statement extended with calls and atomic regions.
struct Stm {
    enum class Kind { skip, assign, seq, ite, loop, call, atomic };
    Kind kind = Kind::skip;
    int line = 0;                 ///< the source line it comes from (0: none)
    nat var = 0;                  ///< assign
    std::optional<Expr> value;    ///< assign
    std::optional<BExpr> cond;    ///< ite, loop
    std::vector<Stm> kids;        ///< seq; ite (then, else); loop (body); atomic (body)
    std::optional<nat> result;    ///< call: x in x := D.g(args)
    std::string component, function;
    std::vector<Expr> args;
    std::set<nat> locks;          ///< atomic: the variables to lock (empty: every location variable it accesses)
    /// loop: a bound on its iterations certified elsewhere (e.g. by the structural recursion of the
    /// Christine function the loop was compiled from), in the variables @0, @1, … standing for the
    /// values of bound_args at the loop's entry; used when no counter is found.
    std::optional<cost::Cost> bound;
    std::vector<Expr> bound_args;
    std::string bound_reason;     ///< where the bound comes from (a note of the certificate)
};

Stm skip();
Stm assign(nat x, Expr e);
Stm seq(std::vector<Stm> ss);
Stm ite(BExpr b, Stm t, Stm f);
Stm loop(BExpr b, Stm body);
Stm call(nat x, std::string component, std::string function, std::vector<Expr> args);  ///< x := D.g(args)
Stm call(std::string component, std::string function, std::vector<Expr> args);         ///< D.g(args)
Stm atomic(Stm body);
/// A plain While statement (mdf/syntax.hpp) as a body.
Stm from_while(const mdf::Stm& s);

std::string show(const Stm& s, const Naming& names = {}, int indent = 0);

/// The contract of a function's API.
struct Api {
    std::map<nat, InputSpec> inputs;  ///< parameter ↦ input interval
    std::optional<Interval> output;   ///< interval of the result
    std::map<nat, Interval> internal; ///< optional bounds on internal variables

    Api& input(nat p, Interval range, bool exact_only = false) {
        inputs[p] = InputSpec{std::move(range), exact_only};
        return *this;
    }
    Api& returns(Interval range) {
        output = std::move(range);
        return *this;
    }
    Api& bound(nat x, Interval range) {
        internal[x] = std::move(range);
        return *this;
    }
};

struct Function {
    std::string name;
    std::vector<nat> params;     ///< registers private to the component
    Stm body;
    std::optional<Expr> result;  ///< returned value, if any
    Api api;
};

struct Component {
    std::string name;
    std::string location;
    std::vector<Function> functions;
};

struct Client {
    std::string name;
    std::string component, function;
    std::vector<InputMode> modes;  ///< how each argument is read
    bool repeat = false;           ///< invoke again after each answer
    std::vector<nat> args;         ///< its registers (created by Architecture::client)
    std::optional<nat> result;
};

struct Race {
    std::string location;
    nat var = 0;
    std::string first, second;  ///< "C.f", "D.g"
    bool write_write = false;   ///< both write (else one reads, the other writes)
};

struct FunctionReport {
    std::string function;  ///< "C.f"
    bool verified = true;
    struct Item {
        std::string what;  ///< "argument 1 of Calc.sqrt", "result", "bound of A.x", "invariant of A.x"
        nat label = 0;
        Interval required, computed;
        bool proven = false;
    };
    std::vector<Item> obligations;
    std::vector<std::string> warnings;
    std::set<nat> unproven_args;      ///< synthetic call-site argument variables not proven (internal use)
    std::set<std::string> unproven;   ///< "result", "bound:<x>", "arg:<site>:<i>"
    /// what an obligation the intervals left open needs to be asked bit-precisely (Architecture::
    /// set_obligation_decider): the function's program and contract, and per open obligation its
    /// block and value
    struct Open {
        std::size_t item = 0;  ///< in `obligations`
        std::string key;       ///< in `unproven`
        nat label = 0;
        std::optional<nat> var;
        std::optional<mdf::Expr> operand;
        Interval required;
    };
    std::vector<Open> open;
    std::shared_ptr<const mdf::Program> program;
    mdf::absint::Contract contract;
    std::set<nat> havoc;   ///< the variables others write meanwhile
    std::set<nat> words;   ///< the 64-bit INTEGER variables
    std::string to_string() const;
};

/// An obligation the interval analysis left open, and its answer from a decision procedure (the
/// bit-precise one, spec/bitprecise.hpp, set by the driver: the architecture does not depend on it)
struct ObligationQuery {
    const FunctionReport* report = nullptr;
    const FunctionReport::Open* open = nullptr;
    std::function<std::string(nat)> name;
};
struct ObligationAnswer {
    bool proven = false;
    std::string note;  ///< how (proven), or the counterexample, or why it is still open
};
using ObligationDecider = std::function<ObligationAnswer(const ObligationQuery&)>;

enum class SyncPolicy { none, automatic };
enum class Monitoring { unproven, always, never };

struct CompileOptions {
    SyncPolicy sync = SyncPolicy::automatic;
    Monitoring monitoring = Monitoring::unproven;
    mdf::MathConfig math{};
    /// Explore the symbolic LTS (finite, for any input) and refuse the
    /// deployment -- std::runtime_error with the shortest trace -- if a
    /// deadlock is reachable.
    bool deadlock_check = true;
    std::size_t deadlock_bound = 50000;  ///< states explored at most (beyond: a note, not an error)
    /// obligations the intervals leave open are asked to it (none: they stay open)
    ObligationDecider decider;
};

/// A deadlock: a reachable configuration without successors, not aborted, in
/// which some client has not finished (its event @<client>.done is still to come).
struct Deadlock {
    std::vector<std::string> waiting;  ///< the clients that have not finished
    std::vector<std::string> trace;    ///< the actions from the initial configuration
    std::string state;
};
struct DeadlockReport {
    bool by_construction = false;  ///< no circular wait is possible: nothing to explore
    std::vector<std::string> cycles;  ///< possible circular waits (components, with the clients)
    bool complete = true;      ///< the whole LTS was explored
    std::size_t states = 0;
    std::size_t aborted = 0;   ///< configurations ending in an abort
    std::vector<Deadlock> deadlocks;  ///< shortest trace first
    std::string to_string() const;
};

/// The certified cost of a function or of a client's computation, in steps
/// of the compiled target (CerCo's labelling approach: the compiler knows how
/// many steps each construct it emits takes -- its cost label --, and the
/// costs are lifted to the source: max over the branches of a test, the bound
/// of a loop times its body, callees composed, there being no recursion).
/// Loop bounds are found for counters: `while (x < e)` (≤, >, ≥) whose body
/// increments (decrements) x by a constant exactly once, at its top level,
/// and assigns neither x elsewhere nor the variables of e; x's initial value
/// is taken from the straight-line code before the loop.  Any other loop has
/// no certified bound (cost ∞).
struct FunctionCost {
    cost::Cost formula;              ///< in the inputs (register names)
    std::map<std::string, cost::Range> ranges;  ///< of the inputs: contracts, invariants
    double worst = 0;                ///< the maximum of the formula over the ranges (∞ if unbounded)
    std::string big_o;
    std::vector<std::string> notes;  ///< loops without a certified bound, …
    /// The messages between locations (CerCo's lifting with another cost per label: a call to another
    /// location is two messages, its request and its reply; every other construct none).  A computation
    /// is sequential (a call waits for its reply), so these are also its distributed time in message delays.
    cost::Cost messages;
    double messages_worst = 0;
    std::string messages_big_o;
};

struct Compiled {
    P system;
    Defs defs;
    RegisterTable regs;
    std::vector<std::string> clients;  ///< their names
    DeadlockReport deadlock;           ///< the deployment-time check (if run)
    FiniteControl control;
    std::vector<std::string> notes;  ///< what is not protected, what is monitored
    std::vector<FunctionReport> reports;
    /// "C.f": the steps from the call received to the result sent (callees included).
    std::map<std::string, FunctionCost> costs;
    /// client: the steps of its whole computation (its inputs, the call, the answer).
    std::map<std::string, FunctionCost> client_costs;
};

class Architecture {
public:
    void location(const std::string& name);
    /// A variable of a location (an ambient), with an optional initial value and invariant.
    /// `exact`: the variable only holds exact numbers (integers, rationals), so
    /// the interval analysis need not round outward for it.
    nat variable(const std::string& location, const std::string& name, std::optional<mdf::Number> init = {},
                 std::optional<Interval> invariant = {}, bool exact = false);
    void component(const std::string& name, const std::string& location);
    /// A register private to a component (parameters, temporaries): "C.name".
    nat local(const std::string& component, const std::string& name);
    void define(const std::string& component, Function f);
    /// A client invoking component.function; returns it (with its registers).
    const Client& client(const std::string& name, const std::string& component, const std::string& function,
                         std::vector<InputMode> modes = {}, bool repeat = false);

    const RegisterTable& registers() const noexcept { return regs_; }
    /// the kind of numbers a register holds (machine integers, binary64, or exact)
    void machine(nat x, mdf::Machine m) { regs_.machine(x, m); }
    const std::vector<Component>& components() const noexcept { return components_; }
    const std::vector<std::string>& locations() const noexcept { return locations_; }
    const std::vector<Client>& clients() const noexcept { return clients_; }
    const Function& function(const std::string& component, const std::string& name) const;
    const Component& component(const std::string& name) const;
    std::optional<Interval> invariant(nat x) const;

    /// Throws std::invalid_argument on: a variable used outside its location or
    /// component, an unknown callee, a wrong arity, recursion, a call or a
    /// nested atomic block inside an atomic block, a contract on a non-parameter.
    void validate() const;

    /// Location variables read / written by C.f (with the same-component calls inlined).
    std::set<nat> reads_of(const std::string& component, const std::string& function) const;
    std::set<nat> writes_of(const std::string& component, const std::string& function) const;

    std::vector<Race> races() const;
    /// The racy variables of a location.
    std::set<nat> racy(const std::string& location) const;

    /// Verify every function; with SyncPolicy::automatic, as protected by the
    /// atomic regions the compiler inserts (no interference inside them).
    /// The obligations the intervals leave open are asked to `decider` (after the last pass), if any.
    std::vector<FunctionReport> verify(const mdf::MathConfig& math = {}, SyncPolicy sync = SyncPolicy::none,
                                       const ObligationDecider& decider = {}) const;
    /// one pass of verify: the results of the functions without an output contract assumed as
    /// `inferred`, those this pass computes in `results`
    std::string named(const std::string& src) const;
    std::vector<FunctionReport> verify_pass(const mdf::MathConfig& math, SyncPolicy sync, const std::map<std::string, Interval>& inferred,
                                            std::map<std::string, Interval>& results) const;

    Compiled compile(const CompileOptions& opt = {}) const;


private:
    RegisterTable regs_;
    std::vector<std::string> locations_;
    std::vector<Component> components_;
    std::vector<Client> clients_;
    std::map<nat, Interval> invariants_;
    std::set<nat> exact_;
};

/// Deadlocks without exploring: a component serves one invocation at a time,
/// and no lock is held across a call, so a deadlock needs a circular wait
/// between components.  `definite`: a client's chain of calls re-entering a
/// busy component (a deadlock as soon as the chain is taken); `cycles`: cycles
/// among components whose calls come from at least two clients (possible
/// deadlocks, to be explored).  Neither: deadlock-free by construction.
struct StaticDeadlocks {
    std::vector<std::string> definite;
    std::vector<std::string> cycles;
};
StaticDeadlocks static_deadlocks(const Architecture& a);

/// Deadlocks of the symbolic LTS (any input) of a compiled system.
DeadlockReport check_deadlocks(const Compiled& c, std::size_t max_states = 200000);
/// Deadlocks of a concrete run on an input word.  A client still waiting for
/// an input when the word is exhausted is not deadlocked.
DeadlockReport check_deadlocks(const Compiled& c, const Inputs& inputs, std::size_t max_states = 200000);

/// "client_<name>": the ambient of a client.
std::string client_ambient(const std::string& name);
/// The membership test e ∈ I as a test of the While language.
BExpr in_interval(const Expr& e, const Interval& range);

}  // namespace amb::arch
