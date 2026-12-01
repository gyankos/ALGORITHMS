// formallogic -- bridge between the dataflow library (mdf) and HML (hml).
// GNU GPL v3 or later (see COPYING).
#include "mdf/program_graph.hpp"

#include <unordered_map>

namespace mdf {

// --------------------------------------------------------------------------- rendering

namespace {

const char* op_string(Aop op) {
    switch (op) {
        case Aop::sum: return "+";
        case Aop::dif: return "-";
        case Aop::tim: return "*";
    }
    return "?";
}

std::string operand(const Expr& e) {
    return e.is_val() ? "(" + to_source(e) + ")" : to_source(e);
}

std::string b_operand(const BExpr& b) {
    return std::holds_alternative<BExpr::BVal>(b.node()) ? "(" + to_source(b) + ")" : to_source(b);
}

}  // namespace

std::string to_source(const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return "x" + std::to_string(p->id);
    if (auto p = std::get_if<Expr::Nat>(&n)) return std::to_string(p->value);
    const auto& v = std::get<Expr::Val>(n);
    return operand(v.lhs) + op_string(v.op) + operand(v.rhs);
}

std::string to_source(const BExpr& b) {
    const auto& n = b.node();
    if (std::holds_alternative<BExpr::TT>(n)) return "true";
    if (std::holds_alternative<BExpr::FF>(n)) return "false";
    if (auto p = std::get_if<BExpr::Not>(&n)) return "!(" + to_source(p->arg) + ")";
    if (auto p = std::get_if<BExpr::BVal>(&n))
        return b_operand(p->lhs) + (p->op == Bop::aand ? "&&" : "||") + b_operand(p->rhs);
    const auto& a = std::get<BExpr::AVal>(n);
    return to_source(a.lhs) + (a.op == Rop::Ge ? ">=" : "<=") + to_source(a.rhs);
}

std::string fact_string(nat var) { return "x" + std::to_string(var); }
std::string fact_string(const Expr& e) { return to_source(e); }
std::string fact_string(const RDef& d) {
    return "x" + std::to_string(d.first) + "@" + (d.second.is_wat ? std::string("?") : std::to_string(d.second.label));
}

// --------------------------------------------------------------------------- program graph

namespace {

/// For every test label: the first label of its "true" branch (then-branch or loop body).
void true_targets(const IdxStm& s, std::unordered_map<nat, nat>& out) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Concat>(&n)) {
        true_targets(p->first, out);
        true_targets(p->second, out);
    } else if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
        out[p->label] = iinit(p->then_branch);
        true_targets(p->then_branch, out);
        true_targets(p->else_branch, out);
    } else if (auto p = std::get_if<IdxStm::While>(&n)) {
        out[p->label] = iinit(p->body);
        true_targets(p->body, out);
    }
}

ProgramStep make_step(const Block& b, size_t src, size_t dst, const std::unordered_map<nat, nat>& truth) {
    if (auto a = std::get_if<AAssign>(&b))
        return {src, fact_string(a->var) + ":=" + to_source(a->value), dst, ProgramStep::Kind::assign, a->var};
    if (std::holds_alternative<ASkip>(b)) return {src, "skip", dst, ProgramStep::Kind::skip};
    const auto& t = std::get<ABVal>(b);
    const std::string cond = to_source(t.cond);
    auto it = truth.find(t.label);
    const bool is_true = it != truth.end() && it->second == dst;
    if (is_true) return {src, cond, dst, ProgramStep::Kind::test_true};
    return {src, "!(" + cond + ")", dst, ProgramStep::Kind::test_false};
}

}  // namespace

ProgramGraph::ProgramGraph(const Program& p)
    : lts_(std::unordered_set<Rel>{}), initial_(p.init()), end_(p.size()) {
    std::unordered_map<nat, nat> truth;
    true_targets(p.labelled(), truth);
    for (const auto& [a, b] : p.flow()) steps_.push_back(make_step(p.get_lth(a), a, b, truth));
    for (nat l : p.final_()) steps_.push_back(make_step(p.get_lth(l), l, end_, truth));
    for (const ProgramStep& s : steps_) rels_.emplace(s.src, s.action, s.dst);
    rebuild();
}

StringSet ProgramGraph::control_actions() const {
    StringSet out;
    for (const auto& s : steps_) out.insert(s.action);
    return out;
}

StringSet ProgramGraph::assignments_to(nat var) const {
    StringSet out;
    for (const auto& s : steps_)
        if (s.kind == ProgramStep::Kind::assign && s.var == var) out.insert(s.action);
    return out;
}

StringSet ProgramGraph::assignments() const {
    StringSet out;
    for (const auto& s : steps_)
        if (s.kind == ProgramStep::Kind::assign) out.insert(s.action);
    return out;
}

StringSet ProgramGraph::tests() const {
    StringSet out;
    for (const auto& s : steps_)
        if (s.kind == ProgramStep::Kind::test_true || s.kind == ProgramStep::Kind::test_false) out.insert(s.action);
    return out;
}

std::string ProgramGraph::fact_action(const std::string& analysis, const std::string& where, const std::string& fact) {
    return analysis + "." + where + ":" + fact;
}

void ProgramGraph::add_annotation(size_t state, const std::string& action) { rels_.emplace(state, action, state); }

// --------------------------------------------------------------------------- HML helpers

ResultSet holds(const LTS& lts, const hml_formula& f) {
    std::vector<ResultSet> repo;
    return semantics(f, lts, repo, 0, {});
}

ResultSet holds(const LTS& lts, const std::vector<System>& system) { return solve_system(system, lts).back(); }

hml_formula any_of(const std::vector<hml_formula>& fs) {
    if (fs.empty()) return hml_formula::FALSEHOOD();
    hml_formula out = fs.front();
    for (size_t k = 1; k < fs.size(); ++k) out = hml_formula::OR(out, fs[k]);
    return out;
}

hml_formula all_of(const std::vector<hml_formula>& fs) {
    if (fs.empty()) return hml_formula{};
    hml_formula out = fs.front();
    for (size_t k = 1; k < fs.size(); ++k) out = hml_formula::AND(out, fs[k]);
    return out;
}

}  // namespace mdf
