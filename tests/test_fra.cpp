// formallogic -- tests of the Fresh Register Automata library (fra/fra.hpp),
// on the examples of Tzevelekos, "Fresh-Register Automata", POPL 2011.
// GNU GPL v3 or later (see COPYING).
#include <functional>
#include <iostream>
#include <map>

#include "fra/fra.hpp"

static int failures = 0;
#define CHECK(c)                                                                         \
    do {                                                                                 \
        if (!(c)) {                                                                      \
            ++failures;                                                                  \
            std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c << "\n";   \
        }                                                                                \
    } while (0)

using namespace fra;

static Word names(std::initializer_list<Name> ns) {
    Word w;
    for (Name n : ns) w.push_back(n);
    return w;
}

/// A0 = ⟨{q0}, q0, {(1,♯)}, {(q0, 1⊛, q0)}, {q0}⟩: words of pairwise distinct names (Example 4).
static Automaton a0() { return {1, 1, 0, {std::nullopt}, {{0, Label::global(0), 0}}, {0}}; }
/// B = ⟨{q0}, q0, {(1,♯)}, {(q0, 1•, q0)}, {q0}⟩: consecutive names distinct (Example 4).
static Automaton b() { return {1, 1, 0, {std::nullopt}, {{0, Label::local(0), 0}}, {0}}; }
/// The 4-state automaton of Example 4: a^j b^k c … with a ≠ b and c globally fresh.
static Automaton example4() {
    Automaton a{1, 4, 0, {std::nullopt}, {}, {3}};
    a.delta = {{0, Label::local(0), 1}, {1, Label::known(0), 1}, {1, Label::local(0), 2}, {2, Label::known(0), 2},
               {2, Label::global(0), 3}, {3, Label::known(0), 1}, {3, Label::local(0), 1}};
    return a;
}

/// Canonical form of a word of names (σ0 empty): rename in order of first occurrence.
static Word canonical(const Word& w) {
    std::map<Name, Name> m;
    Word out;
    for (const Letter& x : w) {
        if (const auto* n = std::get_if<Name>(&x)) {
            auto it = m.find(*n);
            if (it == m.end()) it = m.emplace(*n, m.size()).first;
            out.push_back(it->second);
        } else {
            out.push_back(x);
        }
    }
    return out;
}

/// accepted_words agrees with brute force over names {0..3}, lengths ≤ max.
static void brute_force(const Automaton& a, std::size_t max) {
    const auto reps = accepted_words(a, max);
    std::function<void(Word&)> rec = [&](Word& w) {
        const bool acc = accepts(a, w);
        CHECK(acc == reps.contains(canonical(w)));
        if (w.size() == max) return;
        for (Name n = 0; n < 4; ++n) {
            w.push_back(n);
            rec(w);
            w.pop_back();
        }
    };
    Word w;
    rec(w);
}

int main() {
    // Example 4: L(A0) = 𝔸^⊛, L(B) = consecutive distinct
    CHECK(accepts(a0(), names({})));
    CHECK(accepts(a0(), names({1, 2, 3})));
    CHECK(!accepts(a0(), names({1, 2, 1})));
    CHECK(accepts(b(), names({1, 2, 1})));
    CHECK(!accepts(b(), names({1, 1})));

    const Automaton e = example4();
    CHECK(accepts(e, names({1, 1, 2, 3})));        // a a b c
    CHECK(accepts(e, names({1, 2, 2, 3})));        // a b b c
    CHECK(!accepts(e, names({1, 2, 1})));          // c = a ∈ H
    CHECK(!accepts(e, names({1, 1, 2})));          // not final
    CHECK(!accepts(e, names({1, 2, 3, 3, 4, 1}))); // the second c (= a) is in the history
    CHECK(accepts(e, names({1, 2, 3, 3, 4, 5})));
    CHECK(!accepts(e, names({1, 1, 1})));          // b must differ from a

    // the transition relation of Definition 2
    {
        Configuration c = initial_configuration(e);
        auto s = step(e, c, Letter{Name{7}});
        CHECK(s.size() == 1 && s[0].q == 1 && s[0].sigma[0] == Name{7} && s[0].history == std::set<Name>{7});
    }

    // emptiness (decidable symbolically) and witnesses
    CHECK(!empty(e));
    {
        auto w = witness(e);
        CHECK(w && accepts(e, *w) && w->size() == 3);
    }
    {
        Automaton never{2, 2, 0, {}, {{0, Label::known(1), 1}}, {1}};  // register 2 is never filled
        CHECK(empty(never));
        Automaton later{2, 3, 0, {}, {{0, Label::global(1), 2}, {2, Label::known(1), 1}}, {1}};
        CHECK(!empty(later));
        CHECK(witness(later)->size() == 2);
    }
    {
        Automaton k{1, 2, 0, {Name{9}}, {{0, Label::known(0), 1}}, {1}};  // σ0 = {(1, n9)}
        CHECK(accepts(k, names({9})));
        CHECK(!accepts(k, names({8})));
        Automaton g{1, 2, 0, {Name{9}}, {{0, Label::global(0), 1}}, {1}};
        CHECK(!accepts(g, names({9})));  // a ∉ H ∪ img(σ0)
        CHECK(accepts(g, names({8})));
    }

    // the symbolic graph is finite and small
    CHECK(symbolic_graph(e).nodes.size() == 4);

    // representatives up to permutation agree with brute force
    brute_force(a0(), 4);
    brute_force(b(), 4);
    brute_force(e, 5);

    // validation
    {
        bool threw = false;
        try {
            Automaton bad{2, 1, 0, {Name{1}, Name{1}}, {}, {}};
            bad.validate();
        } catch (const std::invalid_argument&) {
            threw = true;
        }
        CHECK(threw);
    }

    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "fra tests passed\n";
    return 0;
}
