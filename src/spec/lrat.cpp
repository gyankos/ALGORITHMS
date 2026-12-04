// formallogic -- the LRAT checker (spec/lrat.hpp).  GNU GPL v3 or later (see COPYING).
#include "spec/lrat.hpp"

#include <cadical.hpp>

#include <unistd.h>

#include <algorithm>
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

Check certify(const std::vector<std::vector<int>>& cnf) {
    for (const auto& c : cnf)
        if (c.empty()) return {true, 0, {}};  // an empty clause given: nothing to derive
    char path[] = "/tmp/formallogic-lrat-XXXXXX";
    const int fd = mkstemp(path);
    if (fd < 0) return {false, 0, "no temporary file for the proof"};
    close(fd);
    Check out;
    {
        CaDiCaL::Solver solver;
        solver.set("quiet", 1);
        solver.set("lrat", 1);
        solver.set("binary", 0);
        solver.trace_proof(path);
        for (const auto& c : cnf) {
            for (int x : c) solver.add(x);
            solver.add(0);
        }
        const int r = solver.solve();
        solver.flush_proof_trace();
        solver.close_proof_trace();
        if (r != 20) {
            unlink(path);
            return {false, 0, "re-solved, it is not unsatisfiable"};
        }
    }
    std::ifstream in(path);
    out = check(cnf, in);
    if (std::getenv("FORMALLOGIC_KEEP_PROOFS")) {  // (debugging: the CNF beside its proof)
        std::ofstream c(std::string(path) + ".cnf");
        for (const auto& cl : cnf) {
            for (int x : cl) c << x << " ";
            c << "0\n";
        }
    } else
        unlink(path);
    return out;
}

}  // namespace spec::lrat
