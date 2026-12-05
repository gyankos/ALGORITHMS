// formallogic -- Christine in the orchestration language: the functions (and proven theorems)
// of Christine modules, called from the While bodies of the microservices' functions, are
// compiled into the microservice: private code, never exposed, not aligned, not callable by
// clients.  Christine itself calls only Christine.
//
//  * Extraction.  A Christine definition, after the type checker (christine::compile_module),
//    is lowered to a first-order functional program (IR): types and proofs are erased (the
//    parameters whose type is a sort or a proposition: eq, le, and, or, ex, …), a call of a
//    non-recursive definition is inlined, a recursive one (a fixpoint) is a function, specialised
//    for the functions it is given (map f l), and the eliminators are matches.  A proven theorem
//    is a proposition: its proof is erased, and calling it returns 1 (it holds, for any
//    argument).
//
//  * Data.  Every value is a natural number: a Peano type (Zero | Succ n) is its numeral, an
//    enumeration (bool) the index of its constructor (false = 0, true = 1), any other inductive
//    the pairing ⟨c, ⟨a1, ⟨a2, … ⟨ak, 0⟩⟩⟩⟩ of its constructor c (from 0) and its arguments, where
//    ⟨x, y⟩ = p·(2x + 1 + 2p·y), p = 2^bitlen(x): injective, and its bit length is additive
//    (bitlen ⟨x, y⟩ ≤ 2·bitlen x + bitlen y + 2), so a structure of n nodes takes O(n) bits.
//
//  * Execution.  The IR is compiled to blocks (straight-line code ending in a jump, a branch,
//    a call or a return): a call pushes the caller's registers and its continuation on a stack
//    (a number, by the pairing), a return pops them.  One step of the machine runs one block:
//    the machine is a COtt small-step semantics (BlockMachine), and the While code compiled
//    into the microservice is the same machine -- `while (pc != 0) { if (pc == 1) {…} … }`,
//    one iteration per block -- so the steps COtt counts are the iterations the While code runs.
//    The machine is the model the cost certificate bounds; the services run the program on
//    machine words and shared data (spec/christine_rt.hpp), the generated projects as native C++
//    (structured_cpp), each in no more steps than the machine's blocks.
//
//  * Cost.  CerCo's labelling applied to Christine: a function is total (structural
//    recursion), so the number of blocks it runs has a bound in its arguments: at most
//    (size of the decreasing argument + 1) activations -- its value for a Peano type, its bit
//    length (≥ its number of nodes) otherwise --, each running its blocks and its non-recursive
//    calls, the sizes of the other arguments and of the results bounded along the recursion
//    (an argument grows by at most a constant per level; a result is a base case plus at most a
//    constant per level).  The bound is attached to the While loop (Statement::bound), which the
//    certifier uses; the loops of the pairing are bounded by the bit length of the values.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <memory>
#include <tuple>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "ambient/cost.hpp"
#include "christine/christine.hpp"
#include "mdf/numeric.hpp"
#include "operational_semantics/small_step_semantics.h"
#include "spec/spec.hpp"

namespace spec::chr {

using mdf::BigInt;

// ---------------------------------------------------------------- the first-order program

struct Ind {
    enum class Enc { peano, enumeration, general, proposition };
    std::string name;
    std::size_t params = 0;
    struct Ctor {
        std::string name;
        std::vector<char> args;  ///< after the parameters: 'v' a value, 'r' recursive, 'e' erased
        std::vector<int> fields; ///< per argument: the inductive of a value of a concrete inductive type, else -1
        std::size_t kept() const;
    };
    std::vector<Ctor> ctors;
    Enc enc = Enc::general;
};

struct IExpr;
struct Branch;
struct IExpr {
    enum class K { var, num, ctor, call, match, let, unit };
    K k = K::num;
    std::string name;           ///< var; let: the variable
    BigInt value;               ///< num
    int ind = -1, ctor = -1;    ///< ctor (index from 0); match: ind
    int fun = -1;               ///< call
    std::vector<IExpr> args;    ///< ctor (the kept arguments), call; match: the scrutinee; let: bound, body
    std::vector<Branch> branches;  ///< match: one per constructor
};
struct Branch {
    int ctor = 0;
    std::vector<std::string> vars;  ///< one per kept argument
    IExpr body;
};

struct Fun {
    std::string name;                 ///< the Christine definition (specialised: name[f := …])
    std::vector<std::string> params;
    IExpr body;
    bool recursive = false;
};

struct Program {
    std::string entry_name;           ///< as called
    std::vector<Ind> inds;
    std::vector<Fun> funs;            ///< funs[0]: the entry (its parameters: the call's arguments)
    bool proposition = false;         ///< a theorem: the call returns 1
    std::vector<int> param_inds;      ///< per parameter: its inductive (-1: none, or not concrete)
    int result_ind = -1;              ///< the result's inductive (-1: none)
    std::vector<std::string> notes;
    std::string to_string() const;    ///< the IR, in a functional notation
};

/// Extract the definition `name` (as written in the call: qualified or not) called with `arity`
/// arguments; throws std::invalid_argument with the reason it cannot be.
Program extract(const christine::Env& env, const std::string& name, std::size_t arity);

/// The program as structured, recursive While of a private function: a general inductive's values
/// are Type.Ctor(…) taken apart by match, a Peano number a numeral (Succ k is k + 1), an enumeration
/// its index; its functions call each other (recursion: certified terminating)
std::string structured_while(const Program& p, const std::string& name);
/// The program as native C++ for the generated projects: a Peano number, an enumeration's index or
/// a proof is a std::int64_t; a general inductive type a C++ type of its own -- a std::variant of a
/// struct per constructor, its fields typed, shared (std::shared_ptr<const T>: values are immutable);
/// a match a switch on the constructor; a function a C++ function; a field of a type parameter a
/// boxed value (orch::chr::Any).  The arithmetic is the runtime's checked one (orch::chr: an overflow
/// is inadmissible), the prelude's operations on Peano numbers one machine operation each
/// (native_op).  The entry `entry(Ctx&, std::vector<Number>)` converts at the boundary; a step is
/// counted per activation and per match, as the simulation's runtime (spec/christine_rt.hpp) counts.
std::string structured_cpp(const Program& p, const std::string& entry);

/// The prelude's operation on Peano numbers a function is (Coq.plus: "plus"; mult, minus, max, leb,
/// ltb, beq_nat, evenb), run as one machine operation; "" if none.  A name is defined once
/// (christine::compile_module), so Coq.plus is the prelude's.
std::string native_op(const Fun& f);

/// The reference semantics (big-step, call by value): the result, and the activations.
BigInt evaluate(const Program& p, const std::vector<BigInt>& args, std::size_t* calls = nullptr);

/// The structured values of the services (mdf::Data, Type.Ctor tags) and the codes of a program's
/// values: a general inductive's value is its code, a Peano number its numeral, an enumeration its
/// index -- both ways (a field of a type parameter is a number)
BigInt code_of(const Program& p, const mdf::Number& v);
mdf::Number value_of(const Program& p, int ind, const BigInt& code);

/// ⟨x, y⟩ and its inverse
BigInt pair(const BigInt& x, const BigInt& y);
std::pair<BigInt, BigInt> unpair(const BigInt& v);
/// A value of the program as a Christine term (for checking against christine::normalize)
std::string show_value(const Program& p, int ind, const BigInt& v);

// ---------------------------------------------------------------- the block machine

struct Instr {
    enum class K { set_num, copy, inc, dec, pair, unpair };
    K k = K::copy;
    std::string dst, dst2;   ///< unpair: dst = first, dst2 = second
    std::string a, b;        ///< operands (registers)
    BigInt num;
};
struct Block {
    int id = 0;
    int fun = 0;
    std::vector<Instr> code;
    enum class Term { jump, branch, call, ret, halt };
    Term term = Term::jump;
    int next = 0, other = 0;  ///< jump: next; branch: next if test == num, other otherwise
    std::string test;         ///< branch: the register compared
    BigInt with;              ///< branch: the constant
    int callee = 0;           ///< call: the function; next: the continuation
    std::vector<std::string> args;  ///< call: the arguments (registers)
    std::string value;        ///< ret: the register returned
    std::vector<std::string> saved;  ///< call: the caller's registers live after it, pushed (and, on
                                     ///< the continuation, restored in reverse)
};

struct Machine {
    std::vector<Block> blocks;            ///< blocks[i].id == i + 1 (0 halts)
    std::vector<int> entry;               ///< per function: its first block
    std::vector<std::vector<std::string>> regs;  ///< per function: its registers (saved by a call)
    std::vector<std::vector<std::string>> params;
    std::vector<std::size_t> block_count; ///< per function
    std::set<std::string> registers;      ///< all, with pc, sp, rv
};
Machine compile(const Program& p);

/// A configuration: the registers' values (pc, sp, rv included)
struct Config {
    std::map<std::string, BigInt> regs;
    bool operator==(const Config& o) const = default;
};

}  // namespace spec::chr

template <>
struct std::hash<spec::chr::Config> {
    std::size_t operator()(const spec::chr::Config& c) const noexcept {
        std::size_t h = 0;
        for (const auto& [k, v] : c.regs) h = h * 31 + std::hash<std::string>{}(k) * 7 + v.hash();
        return h;
    }
};

namespace spec::chr {

/// The machine as a COtt small-step semantics: one step runs one block (label: "b<id>")
class BlockMachine : public small_step_semantics<Config, std::string> {
public:
    explicit BlockMachine(const Machine& m);
    std::shared_ptr<Config> start(const std::vector<BigInt>& args) const;
    std::optional<Config> step(const Config& c) const;
    /// Run to the end: the result and the number of steps (blocks run)
    std::pair<BigInt, std::size_t> run(const std::vector<BigInt>& args, std::size_t max_steps = 50000000) const;
    /// The same, with the largest bit length of the values it handled
    std::tuple<BigInt, std::size_t, std::size_t> run_measured(const std::vector<BigInt>& args, std::size_t max_steps = 50000000) const;

private:
    const Machine& m_;
};

// ---------------------------------------------------------------- the cost certificate

struct Certificate {
    amb::cost::Cost blocks;   ///< bound on the blocks run (the machine's steps), in @0, @1, … (the arguments)
    amb::cost::Cost bits;     ///< bound on the bit length of every value the machine handles
    amb::cost::Cost result;   ///< bound on the result (its value; for a non-Peano result: its contents)
    std::vector<std::string> notes;
    /// the bound is Θ of the worst case (for the arguments' sizes), not only an upper bound: the
    /// Master theorem's cases, polynomial or subtract-and-conquer
    bool tight = false;
};
Certificate certify(const Program& p, const Machine& m);
/// When the bound is not polynomial (fact), but the arguments range over a finite box (the
/// contract): the worst case over every input of the box, by running the machine (COtt) on each
/// -- exact, hence certified.  nullopt if the box is too large (more than `limit` inputs).
std::optional<Certificate> certify_by_enumeration(const Program& p, const Machine& m,
                                                  const std::vector<std::pair<long long, long long>>& box, std::size_t limit = 20000);

// ---------------------------------------------------------------- While

/// The While code of a call: the arguments copied into the call's registers (prefix_a0, …), the
/// machine's loop (bounded by the certificate), the result in `result`.  `prefix` names the
/// service's private registers it uses (all returned in `locals`).
struct Compiled {
    std::vector<Statement> code;
    std::vector<std::string> locals;
    std::string text;  ///< the private function, in the language's syntax (for the IDE)
    std::shared_ptr<const FunctionDecl> decl;  ///< the same, as a declaration
};
Compiled to_while(const Program& p, const Machine& m, const Certificate& cert, const std::string& prefix,
                  const std::vector<Expr>& args, const Target& result);

// ---------------------------------------------------------------- in a specification

/// The Christine calls of a specification compiled into its services: each call M.f(…) (or f(…),
/// not a function of the language) in a function's body becomes the While code of the call, before
/// the statement using it (in a loop's condition: also at the end of its body), in private locals
/// of the service.  The modules are type checked (christine::compile_module) and cleared.  Throws
/// ParseError on a module that does not check, or a call that cannot be compiled.
std::vector<PrivateFunction> lower(Specification& s);
/// Whether a specification uses Christine (modules, or calls of functions not of the language).
bool uses_christine(const Specification& s);

}  // namespace spec::chr
