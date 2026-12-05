// formallogic -- the Christine runtime of the services: the extracted program (spec/christine.hpp)
// run on machine words and shared immutable data.
//
//  * A Peano number, an enumeration's constructor, a proof (1) are one 64-bit word; a value of a
//    general inductive type is a node -- its constructor and its fields -- shared, never copied
//    (values are immutable: no race, no aliasing to guard against).  A successor past 2^63 - 1 is
//    an overflow: inadmissible, as the language's own int64 operations are (spec/machine_ops).
//  * A match is a jump on the constructor's index (the program's matches have one case per
//    constructor, in order: the nested patterns were compiled by the desugaring), and a matched
//    variable that is dead afterwards gives its node's fields away: moved, not copied, when the node
//    has no other owner.
//  * The prelude's arithmetic on Peano numbers (Coq.plus, mult, minus, max, leb, ltb, beq_nat,
//    evenb) is the machine's: one checked operation, not n activations.  A name is defined once
//    (christine::compile_module), so Coq.plus is the prelude's; tests/test_christine_spec.cpp checks
//    each against the program's own definition.
//  * The evaluation keeps its own stack (no recursion of the host): a structural recursion as deep
//    as its argument is large runs in memory, not on the C++ stack.
// Steps: one per activation and per match -- no more than the blocks of the machine the
// certificate bounds (each activation and each match runs at least one block of it).
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "mdf/numeric.hpp"
#include "spec/christine.hpp"

namespace spec::chr::rt {

struct Node;
using NodeP = std::shared_ptr<const Node>;

/// A value: a word (Peano number, enumeration index, proof), or a node (general inductive)
struct Val {
    std::int64_t n = 0;
    NodeP p;
};
struct Node {
    int ind = -1, ctor = 0;
    std::vector<Val> fields;
};

/// A value past the machine's words (a successor of 2^63 - 1, a product too large, …)
struct Overflow : std::runtime_error {
    using std::runtime_error::runtime_error;
};

struct Stats {
    std::size_t steps = 0;      ///< activations and matches
    std::size_t natives = 0;    ///< machine operations in place of the prelude's recursions
    std::size_t max_depth = 0;  ///< the deepest stack of activations
    std::size_t moved = 0;      ///< nodes whose fields a match took without copying
};

class Runtime {
public:
    /// natives = false: the prelude's operations run as the program defines them (to check the two agree)
    explicit Runtime(const Program& p, bool natives = true);
    ~Runtime();
    Runtime(const Runtime&) = delete;
    Runtime& operator=(const Runtime&) = delete;

    /// The entry's result on these arguments (throws Overflow, or std::runtime_error)
    Val run(std::vector<Val> args, Stats* stats = nullptr) const;

    /// The services' values (numbers, Type.Ctor(…)) as values of the inductive `ind` (-1: a word),
    /// and back
    Val of_number(const mdf::Number& v, int ind) const;
    mdf::Number to_number(const Val& v, int ind) const;

    /// the functions run by the machine's operations (their names)
    std::vector<std::string> natives() const;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

}  // namespace spec::chr::rt
