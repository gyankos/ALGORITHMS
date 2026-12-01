// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Functions on programs from dataflow/dataflow.ma (labelling, init, final,
// blocks, labels, flow, free variables, arithmetic sub-expressions) and
// AExpA / AExpB from dataflow/framework.ma.
//
// Each Matita function is ported one-to-one with the same name and the same
// result (including list order).  `Program` additionally caches, for one
// program, the values the analyses would otherwise recompute at every step.
#pragma once

#include <unordered_map>
#include <utility>

#include "mdf/syntax.hpp"

namespace mdf {

/// An edge of the flow graph: 〈from, to〉 (Matita `ℕ×ℕ`).
using Flow = std::pair<nat, nat>;

// --------------------------------------------------------------------------- labelling

/// `depth s`: number of labels of s minus one.
nat depth(const Stm& s);
/// `stm_to_idx_list n s`: label s starting from n.
IdxStm stm_to_idx_list(nat n, const Stm& s);
/// `stmc s`: label s starting from 0.
IdxStm stmc(const Stm& s);

// --------------------------------------------------------------------------- init / final / blocks

nat iinit(const IdxStm& s);
nat init(const Stm& s);
List<nat> ffinal(const IdxStm& s);
List<nat> final_(const Stm& s);  ///< `final` (a contextual keyword in C++).

List<Block> bblocks(const IdxStm& s);
List<Block> blocks(const Stm& s);

/// `get_lth_of_list ls l`: first block labelled l, or `askip 99` if none.
Block get_lth_of_list(const List<Block>& ls, nat l);
/// `get_lth s l` = get_lth_of_list (blocks s) l.
Block get_lth(const Stm& s, nat l);
/// `get_blth s l` = get_lth_of_list (bblocks s) l.
Block get_blth(const IdxStm& s, nat l);

List<nat> llabels(const List<Block>& bs);
List<nat> labels(const Stm& s);

// --------------------------------------------------------------------------- flow

List<Flow> fflow(const IdxStm& s);
List<Flow> flow(const Stm& s);
/// `fflowR s`: the reversed flow of s (note: takes an unlabelled stm, as in Matita).
List<Flow> fflowR(const Stm& s);

// --------------------------------------------------------------------------- variables & expressions

List<nat> FVe(const Expr& e);
List<nat> FVb(const BExpr& e);
List<nat> FV(const IdxStm& s);

List<Expr> AExp_a(const Expr& e);
List<Expr> AExp_b(const BExpr& e);
List<Expr> AExp(const IdxStm& s);
List<Expr> AExpA(const IdxStm& s);  ///< framework.ma
List<Expr> AExpB(const IdxStm& s);  ///< framework.ma

// --------------------------------------------------------------------------- cached program

/// A program together with everything the Matita code derives from it
/// (stmc, blocks, flow, FV, AExp, init, final).  Purely a cache: every member
/// equals the corresponding Matita function applied to `source()`.
class Program {
public:
    explicit Program(Stm s);

    const Stm& source() const noexcept { return source_; }
    const IdxStm& labelled() const noexcept { return labelled_; }       ///< stmc S
    const List<Block>& blocks() const noexcept { return blocks_; }      ///< blocks S
    const List<nat>& labels() const noexcept { return labels_; }        ///< labels S
    const List<Flow>& flow() const noexcept { return flow_; }           ///< flow S
    const List<Flow>& flowR() const noexcept { return flowR_; }         ///< fflowR S
    const List<nat>& FV() const noexcept { return fv_; }                ///< FV (stmc S)
    const List<Expr>& AExp() const noexcept { return aexp_; }           ///< AExp (stmc S)
    nat init() const noexcept { return init_; }                         ///< init S
    const List<nat>& final_() const noexcept { return final_labels_; }  ///< final S
    nat size() const noexcept { return blocks_.size(); }                ///< length (blocks S)

    /// `get_lth S l`, in O(1) through a hash map (same result as the linear search).
    const Block& get_lth(nat l) const;

private:
    Stm source_;
    IdxStm labelled_;
    List<Block> blocks_;
    List<nat> labels_;
    List<Flow> flow_;
    List<Flow> flowR_;
    List<nat> fv_;
    List<Expr> aexp_;
    nat init_;
    List<nat> final_labels_;
    std::unordered_map<nat, std::size_t> block_by_label_;  // label -> first index in blocks_
    Block missing_ = ASkip{99};
};

}  // namespace mdf
