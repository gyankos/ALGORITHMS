// formallogic -- Christine: the reduction of a term as a COtt small-step semantics.
// One step contracts the head redex with one of the rules `reduce` applies:
//   δ x      a defined name unfolds to its definition (or an inductive's name to the inductive)
//   ζ        let x := v in b  ->  b[v/x]
//   β        (λ x : A -> b) a  ->  b[a/x]
//   μ f      a fixpoint applied to a constructor in its decreasing argument unfolds
//   ι C      an eliminator on the constructor C takes its case (with the induction hypotheses)
//   ν        a numeral in an eliminator becomes Succ (… Zero)
//   κ        a constructor takes one more argument
//   drop     an eliminator applied to an argument drops it (as the original's `reduce` does;
//            with the corrected desugaring the argument is kept: the head steps inside)
// and, inside a head that cannot be contracted, the step of its function, of its scrutinee
// or of the argument a fixpoint is waiting for.  A term with no step is in head normal form,
// and convertible (`equal`) to what `reduce` gives: tests/test_christine.cpp checks it.
// The configurations are the terms, so `visit` builds the reduction graph (a path: the
// strategy is deterministic), and the number of steps is the cost of an evaluation.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include <operational_semantics/small_step_semantics.h>

#include "christine/christine.hpp"

namespace christine {

std::optional<T> unfold_fixpoint_step(const Env& e, const T& fix, const std::vector<T>& args);
std::optional<T> iota_step(const Env& e, const T& ind, const T& constructor_value);
std::optional<T> delta_step(const Env& e, const std::string& name);

/// A configuration: a term (equal when the terms are, hashed by their printed form)
struct Term {
    T t;
    bool operator==(const Term& o) const { return deep_equal(t, o.t); }
};

}  // namespace christine

template <>
struct std::hash<christine::Term> {
    std::size_t operator()(const christine::Term& x) const noexcept { return std::hash<std::string>{}(christine::to_string(x.t)); }
};

namespace christine {

class HeadReduction : public small_step_semantics<Term, std::string> {
public:
    explicit HeadReduction(Env env) : env_(std::move(env)) {
        add_rule([](const std::shared_ptr<Term>& c) { return c && c->t; },
                 [this](language_semantics<Term, std::string, Term>*, const std::shared_ptr<Term>& c) {
                     std::vector<std::pair<std::string, std::shared_ptr<Term>>> out;
                     if (auto s = step(c->t)) out.emplace_back(s->first, std::make_shared<Term>(Term{s->second}));
                     return out;
                 });
    }

    /// One step: its label and the term reached; nothing in head normal form
    std::optional<std::pair<std::string, T>> step(const T& t) const {
        if (!t) return std::nullopt;
        switch (t->k) {
            case Node::K::Var: {
                if (t->name == "Any" || t->name == "U-1") return std::nullopt;
                auto d = delta_step(env_, t->name);
                if (!d || deep_equal(*d, t)) return std::nullopt;
                return std::make_pair("δ " + t->name, *d);
            }
            case Node::K::Let: {
                T b = t->b;
                for (auto it = t->decls.rbegin(); it != t->decls.rend(); ++it) b = subst(it->first, it->second, b);
                return std::make_pair(std::string("ζ"), b);
            }
            case Node::K::Ind: {
                const T& s = t->b;
                if (is(s, Node::K::Number)) return std::make_pair(std::string("ν"), with_scrutinee(t, unfold_number(s->value)));
                if (is(s, Node::K::Constr)) {
                    if (auto r = iota_step(env_, t, s)) return std::make_pair("ι " + constructor_name(s), *r);
                    return std::nullopt;
                }
                if (auto inner = step(s)) return std::make_pair(inner->first, with_scrutinee(t, inner->second));
                return std::nullopt;
            }
            case Node::K::App: {
                auto [head, args] = collect_app_args(t);
                if (is(t->a, Node::K::Ind) && options().original_desugaring) return std::make_pair(std::string("drop"), t->a);
                if (is(t->a, Node::K::Lam)) return std::make_pair(std::string("β"), subst(t->a->name, t->b, t->a->b));
                if (is(t->a, Node::K::Constr)) {
                    std::vector<T> as = t->a->args;
                    as.push_back(t->b);
                    return std::make_pair(std::string("κ"), constr(t->a->index, t->a->ind, as));
                }
                if (is(head, Node::K::Fixpoint)) {
                    std::vector<T> all = head->args;
                    all.insert(all.end(), args.begin(), args.end());
                    if (auto u = unfold_fixpoint_step(env_, head, all)) return std::make_pair("μ " + head->name, *u);
                    // the fixpoint waits: a step of the first argument that has one
                    for (std::size_t i = 0; i < args.size(); ++i)
                        if (auto s = step(args[i])) {
                            T r = head;
                            for (std::size_t j = 0; j < args.size(); ++j) r = app(r, j == i ? s->second : args[j]);
                            return std::make_pair(s->first, r);
                        }
                    return std::nullopt;
                }
                if (auto f = step(t->a)) return std::make_pair(f->first, app(f->second, t->b));
                return std::nullopt;
            }
            default: return std::nullopt;
        }
    }

    /// The steps from t to its head normal form (at most max_steps)
    std::vector<std::pair<std::string, T>> trace(const T& t, std::size_t max_steps = 100000) const {
        std::vector<std::pair<std::string, T>> out;
        T cur = t;
        while (out.size() < max_steps) {
            auto s = step(cur);
            if (!s) break;
            cur = s->second;
            out.push_back(*s);
        }
        return out;
    }
    /// The head normal form, and the number of steps to it
    std::pair<T, std::size_t> evaluate(const T& t, std::size_t max_steps = 100000) const {
        auto tr = trace(t, max_steps);
        return {tr.empty() ? t : tr.back().second, tr.size()};
    }

private:
    Env env_;
    static T with_scrutinee(const T& ind, const T& s) { return ind_elim(ind->ind, ind->a, ind->args, s, ind->fix_name, ind->fix_args, ind->has_fix_args); }
    static std::string constructor_name(const T& c) {
        for (const auto& k : c->ind->constrs)
            if (k.index == c->index) return k.name;
        return c->ind->name + "#" + std::to_string(c->index);
    }
};

}  // namespace christine
