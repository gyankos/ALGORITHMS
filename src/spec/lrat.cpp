// formallogic -- the LRAT checker (spec/lrat.hpp).  GNU GPL v3 or later (see COPYING).
#include "spec/lrat.hpp"

#include <cadical.hpp>


#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <unordered_map>

namespace spec::lrat {

Check check(const std::vector<std::vector<int>>& clauses, std::istream& proof) {
    Check out;
    // The input clauses take the identifiers the proof's own clauses do not, in order: a solver
    // that writes lemmas while the input is still being added (CaDiCaL strengthens a clause with a
    // literal already false) interleaves the two.  Sound whatever the numbering: every clause held
    // is an input clause or a lemma checked here.
    std::unordered_map<long long, std::vector<int>> db;
    long long next_id = 1;
    std::size_t next_input = 0;
    auto ensure = [&](long long id) {  // the identifiers up to id that are not lemmas: inputs
        while (next_id <= id && next_input < clauses.size()) {
            std::vector<int> c = clauses[next_input++];
            std::sort(c.begin(), c.end());
            c.erase(std::unique(c.begin(), c.end()), c.end());
            db.emplace(next_id++, std::move(c));
        }
    };
    auto fail = [&](const std::string& why) {
        out.ok = false;
        out.error = why;
        return out;
    };
    std::unordered_map<int, signed char> val;  // literal's variable ↦ +1 true / -1 false
    auto value = [&](int l) {
        auto it = val.find(l > 0 ? l : -l);
        if (it == val.end()) return 0;
        return l > 0 ? it->second : -it->second;
    };
    std::string line;
    while (std::getline(proof, line)) {
        if (line.empty() || line[0] == 'c') continue;
        std::istringstream in(line);
        long long id;
        if (!(in >> id)) continue;
        std::string tok;
        if (!(in >> tok)) return fail("line without content: " + line);
        if (tok == "d") {  // deletions
            long long d;
            while (in >> d && d != 0) {
                ensure(d);
                db.erase(d);
            }
            continue;
        }
        ensure(id - 1);
        if (next_id != id) return fail("lemma " + std::to_string(id) + ": out of sequence");
        ++next_id;
        // the clause, then the hints
        std::vector<int> clause;
        long long x = std::stoll(tok);
        while (x != 0) {
            clause.push_back(static_cast<int>(x));
            if (!(in >> x)) return fail("unterminated clause " + std::to_string(id));
        }
        std::vector<long long> hints;
        while (in >> x && x != 0) hints.push_back(x);
        // reverse unit propagation along the hints
        val.clear();
        bool conflict = false;
        for (int l : clause) val[l > 0 ? l : -l] = l > 0 ? -1 : 1;  // the clause assumed false
        for (std::size_t h = 0; h < hints.size() && !conflict; ++h) {
            if (hints[h] < 0) return fail("lemma " + std::to_string(id) + ": a RAT step (not accepted)");
            if (hints[h] >= id) return fail("lemma " + std::to_string(id) + ": a hint to a later clause");
            auto it = db.find(hints[h]);
            if (it == db.end()) return fail("lemma " + std::to_string(id) + ": unknown hint " + std::to_string(hints[h]));
            int unassigned = 0, unit = 0;
            bool satisfied = false;
            for (int l : it->second) {
                const int v = value(l);
                if (v > 0) { satisfied = true; break; }
                if (v == 0) { ++unassigned; unit = l; }
            }
            if (satisfied) return fail("lemma " + std::to_string(id) + ": hint " + std::to_string(hints[h]) + " is satisfied, not unit");
            if (unassigned == 0) conflict = true;
            else if (unassigned == 1) val[unit > 0 ? unit : -unit] = unit > 0 ? 1 : -1;
            else return fail("lemma " + std::to_string(id) + ": hint " + std::to_string(hints[h]) + " is not unit");
        }
        if (!conflict) return fail("lemma " + std::to_string(id) + ": the hints do not reach a conflict");
        ++out.lemmas;
        std::sort(clause.begin(), clause.end());
        clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
        if (clause.empty()) {
            out.ok = true;
            return out;
        }
        db[id] = std::move(clause);
    }
    return fail("the proof does not derive the empty clause");
}

// ---------------------------------------------------------------- in memory

namespace {
std::vector<int> canonical(std::vector<int> c) {
    std::sort(c.begin(), c.end());
    c.erase(std::unique(c.begin(), c.end()), c.end());
    return c;
}
}  // namespace

Online::~Online() {
    if (solver_) solver_->disconnect_proof_tracer(static_cast<CaDiCaL::Tracer*>(this));
}

void Online::connect(CaDiCaL::Solver& s) {
    s.connect_proof_tracer(static_cast<CaDiCaL::Tracer*>(this), true);
    solver_ = &s;
}

void Online::add(const std::vector<int>& clause) { ++given_[canonical(clause)]; }

void Online::assume(int lit) {
    if (concluded_) {  // (a new query)
        mine_.clear();
        concluded_ = refuted_ = false;
    }
    mine_.push_back(lit);
}

void Online::add_assumption(int lit) { assumptions_.push_back(lit); }

void Online::add_original_clause(int64_t id, bool, const std::vector<int>& c, bool restore) {
    std::vector<int> k = canonical(c);
    if (restore) {
        // a clause weakened before (moved aside by the solver), back: the same clause only
        auto it = weakened_.find(id);
        if (it == weakened_.end() || it->second != k) return fail("clause " + std::to_string(id) + ": restored, but never weakened so");
        weakened_.erase(it);
    } else {
        // one of the program's own clauses (the solver may report it before or after it is
        // simplified at the root: a clause the program gave, as a set, or a superset of one is not
        // accepted -- only the clause itself)
        auto it = given_.find(k);
        if (it == given_.end() || it->second == 0) return fail("clause " + std::to_string(id) + ": an original clause the program never gave");
        --it->second;
    }
    db_[id] = std::move(k);
}

bool Online::rup(int64_t id, const std::vector<int>& clause, const std::vector<int64_t>& chain) {
    // reverse unit propagation along the antecedents: the clause assumed false, each antecedent
    // unit (or the last, falsified)
    std::unordered_map<int, signed char> val;
    auto value = [&](int l) {
        auto it = val.find(l > 0 ? l : -l);
        if (it == val.end()) return 0;
        return l > 0 ? static_cast<int>(it->second) : -static_cast<int>(it->second);
    };
    for (int l : clause) val[l > 0 ? l : -l] = l > 0 ? -1 : 1;
    for (int64_t h : chain) {
        if (h < 0) {
            fail("clause " + std::to_string(id) + ": a RAT step (not accepted)");
            return false;
        }
        auto it = db_.find(h);
        if (it == db_.end()) {
            fail("clause " + std::to_string(id) + ": unknown antecedent " + std::to_string(h));
            return false;
        }
        int unassigned = 0, unit = 0;
        for (int l : it->second) {
            const int v = value(l);
            if (v > 0) {
                fail("clause " + std::to_string(id) + ": antecedent " + std::to_string(h) + " is satisfied, not unit");
                return false;
            }
            if (v == 0) {
                ++unassigned;
                unit = l;
            }
        }
        if (unassigned == 0) return true;  // a conflict: the clause follows
        if (unassigned > 1) {
            fail("clause " + std::to_string(id) + ": antecedent " + std::to_string(h) + " is not unit");
            return false;
        }
        val[unit > 0 ? unit : -unit] = unit > 0 ? 1 : -1;
    }
    fail("clause " + std::to_string(id) + ": its antecedents do not reach a conflict");
    return false;
}

void Online::add_derived_clause(int64_t id, bool, int witness, const std::vector<int>& c, const std::vector<int64_t>& chain) {
    if (witness) return fail("clause " + std::to_string(id) + ": a step with a witness (RAT, not accepted)");
    std::vector<int> k = canonical(c);
    if (!rup(id, k, chain)) return;
    ++lemmas_;
    db_[id] = std::move(k);
}

void Online::delete_clause(int64_t id, bool, const std::vector<int>&) { db_.erase(id); }

void Online::weaken_minus(int64_t id, const std::vector<int>& c) { weakened_[id] = canonical(c); }

void Online::add_assumption_clause(int64_t id, const std::vector<int>& c, const std::vector<int64_t>& chain) {
    // the negation of some assumptions, derived from the formula
    std::vector<int> k = canonical(c);
    for (int l : k)
        if (std::find(assumptions_.begin(), assumptions_.end(), -l) == assumptions_.end())
            return fail("assumption clause " + std::to_string(id) + ": " + std::to_string(l) + " negates no assumption given");
    if (!rup(id, k, chain)) return;
    ++lemmas_;
    db_[id] = k;
    assumption_clauses_.push_back(id);
}

void Online::reset_assumptions() {
    assumptions_.clear();
    assumption_clauses_.clear();
    core_.clear();
}

void Online::conclude_unsat(CaDiCaL::ConclusionType t, const std::vector<int64_t>& ids) {
    concluded_ = true;
    if (t == CaDiCaL::CONFLICT) {
        auto it = ids.empty() ? db_.end() : db_.find(ids.back());
        if (it == db_.end() || !it->second.empty()) return fail("concluded by a conflict, but no empty clause was derived");
        refuted_ = true;
        return;
    }
    if (t == CaDiCaL::ASSUMPTIONS) {
        if (ids.size() != 1 || std::find(assumption_clauses_.begin(), assumption_clauses_.end(), ids[0]) == assumption_clauses_.end())
            return fail("concluded by the assumptions, but not with an assumption clause derived here");
        core_ = db_.at(ids[0]);
        // the core: negations of assumptions the program itself gave for this query
        for (int l : core_)
            if (std::find(mine_.begin(), mine_.end(), -l) == mine_.end())
                return fail("the core's " + std::to_string(l) + " negates no assumption the program gave");
        refuted_ = true;
        return;
    }
    fail("concluded by a constraint (not used here)");
}

Check Online::conclude(CaDiCaL::Solver& s) {
    if (!concluded_) s.conclude();
    Check out;
    out.lemmas = lemmas_;
    if (!error_.empty()) {
        out.error = error_;
        return out;
    }
    if (!refuted_) {
        out.error = "the solver concluded nothing checked";
        return out;
    }
    out.ok = true;
    return out;
}

namespace {
struct Deadline : CaDiCaL::Terminator {
    std::chrono::steady_clock::time_point at;
    bool terminate() override { return std::chrono::steady_clock::now() > at; }
};
}  // namespace

Check certify(const std::vector<std::vector<int>>& cnf, double seconds) {
    for (const auto& c : cnf)
        if (c.empty()) return {true, 0, {}};  // an empty clause given: nothing to derive
    CaDiCaL::Solver solver;
    solver.set("quiet", 1);
    Online proof;
    proof.connect(solver);
    Deadline d;
    if (seconds > 0) {
        d.at = std::chrono::steady_clock::now() + std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(seconds));
        solver.connect_terminator(&d);
    }
    for (const auto& c : cnf) {
        proof.add(c);
        for (int x : c) solver.add(x);
        solver.add(0);
    }
    const int r = solver.solve();
    if (r != 20) return {false, 0, r == 10 ? "re-solved, it is not unsatisfiable" : "the solver gave no answer in time"};
    return proof.conclude(solver);
}

}  // namespace spec::lrat
