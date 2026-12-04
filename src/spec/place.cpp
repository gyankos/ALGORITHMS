// formallogic -- placement of the use cases' activities (see spec/place.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/place.hpp"

#include <algorithm>
#include <cctype>
#include <cmath>
#include <functional>
#include <sstream>

#include "onto/alignment.hpp"
#include "onto/similarity.hpp"

namespace spec::place {

namespace {

/// The words of a name: split at '_', ' ', '-' and at lower→upper changes (EnemyAI: enemy, ai).
std::vector<std::string> words(const std::string& n) {
    std::vector<std::string> out;
    std::string w;
    auto flush = [&] {
        if (!w.empty()) out.push_back(w);
        w.clear();
    };
    for (std::size_t i = 0; i < n.size(); ++i) {
        const unsigned char c = static_cast<unsigned char>(n[i]);
        if (c == '_' || c == ' ' || c == '-') {
            flush();
            continue;
        }
        if (std::isupper(c) && i > 0 && std::islower(static_cast<unsigned char>(n[i - 1]))) flush();
        w += static_cast<char>(std::tolower(c));
    }
    flush();
    return out;
}

const std::set<std::string> stop = {"by", "of", "the", "a", "an", "to", "for", "with", "on", "in", "at"};

/// The words of an activity that may name its service: all but the stop words.
std::vector<std::string> objects(const std::string& activity) {
    auto ws = words(activity);
    std::vector<std::string> out;
    for (const auto& w : ws)
        if (!stop.contains(w)) out.push_back(w);
    return out;
}

bool is_service(const Specification& s, const std::string& n) {
    return std::any_of(s.services.begin(), s.services.end(), [&](const Service& x) { return x.name == n; });
}
bool is_user(const Specification& s, const std::string& n) {
    return std::any_of(s.intents.begin(), s.intents.end(), [&](const Intent& x) { return x.name == n; });
}

/// Every endpoint, data target and condition of the rules, for reading and rewriting.
struct Visitor {
    std::function<void(std::string&, bool callee_side)> endpoint;  ///< call/return/link endpoints
    std::function<void(Target&)> target;
    std::function<void(Hml&, const ActionSpec&)> step;  ///< a modality with one action (before its kids)

    void expr(Expr& e) {
        if (e.kind == Expr::Kind::target) target(e.target);
        for (auto& k : e.kids) expr(k);
    }
    void cond(Cond& c) {
        for (auto& x : c.sides) expr(x);
        for (auto& k : c.kids) cond(k);
    }
    void action(ActionSpec& a) {
        if (a.kind == ActionSpec::Kind::call || a.kind == ActionSpec::Kind::ret) endpoint(a.text, true);
        if (a.kind == ActionSpec::Kind::link) {
            endpoint(a.text, false);
            endpoint(a.to, true);
        }
        for (auto& p : a.parts) action(p);
    }
    void hml(Hml& h) {
        if ((h.kind == Hml::Kind::box || h.kind == Hml::Kind::diamond) && h.actions.size() == 1 && step) step(h, h.actions[0]);
        for (auto& a : h.actions) action(a);
        if (h.kind == Hml::Kind::data) cond(h.data);
        for (auto& a : h.args) {
            action(a.action);
            if (a.where) cond(*a.where);
        }
        for (auto& k : h.kids) hml(k);
    }
    void spec(Specification& s) {
        for (auto& p : s.properties)
            if (!p.deadlockfree) hml(p.formula);
        for (auto& e : s.equations) hml(e.body);
        for (auto& w : s.pathways) {
            if (w.kind != Pathway::Kind::disable) endpoint(w.from, false);
            endpoint(w.to, true);
        }
    }
};

std::string endpoint_head(const std::string& e) { return e.substr(0, e.find('.')); }

}  // namespace

std::string Activity::verb() const {
    const auto ws = words(name);
    return ws.empty() ? name : ws[0];
}

std::string Failure::to_string(const std::vector<Activity>& as) const {
    const std::string a = activity ? as.at(*activity).name : "";
    switch (kind) {
        case Kind::no_candidate: return a + ": no service where it can be (its location has none)";
        case Kind::over_threshold: return a + ": no service aligns with it within the threshold";
        case Kind::none_certified: return "no placement tried is certified";
    }
    return "";
}

bool needs_placement(const Specification& s0) {
    Specification s = s0;
    bool any = false;
    Visitor v;
    v.endpoint = [&](std::string& e, bool) {
        // (an activity is unqualified; S.f with S not yet a service is one the generator creates)
        if (!e.empty() && e.find('.') == std::string::npos && !is_service(s, endpoint_head(e)) && !is_user(s, e)) any = true;
    };
    v.target = [](Target&) {};
    v.spec(s);
    for (const auto& i : s.intents) any = any || i.service.empty();
    return any && !s.services.empty();
}

Placement rank(const Specification& s0, std::size_t limit) {
    Placement out;
    Specification s = s0;
    std::map<std::string, std::size_t> index;
    auto activity = [&](const std::string& n) -> Activity& {
        if (!index.contains(n)) {
            index[n] = out.activities.size();
            out.activities.push_back(Activity{n, {}, {}, std::nullopt, false});
        }
        return out.activities[index.at(n)];
    };
    // the activities: the endpoints that are neither services nor users, and the intents' functions
    for (const auto& i : s.intents)
        if (i.service.empty()) activity(i.function).entry = true;
    {
        Visitor v;
        v.endpoint = [&](std::string& e, bool) {
            if (!e.empty() && e.find('.') == std::string::npos && !is_service(s, e) && !is_user(s, e)) activity(e);
        };
        v.target = [](Target&) {};
        v.spec(s);
    }
    // their data: a.x; the location variables of their steps' conditions; the location of their returns
    auto add = [](std::vector<std::string>& v, const std::string& x) {
        if (std::find(v.begin(), v.end(), x) == v.end()) v.push_back(x);
    };
    {
        Visitor v;
        v.endpoint = [](std::string&, bool) {};
        v.target = [&](Target& t) {
            if (t.path.size() >= 2 && index.contains(t.path[0])) add(out.activities[index.at(t.path[0])].data, t.path[1]);
        };
        v.spec(s);
    }
    {
        Visitor v;
        v.endpoint = [](std::string&, bool) {};
        v.target = [](Target&) {};
        v.step = [&](Hml& h, const ActionSpec& a) {
            if ((a.kind != ActionSpec::Kind::call && a.kind != ActionSpec::Kind::ret) || !index.contains(a.text)) return;
            Activity& act = out.activities[index.at(a.text)];
            Visitor w;
            w.endpoint = [](std::string&, bool) {};
            w.target = [&](Target& t) {
                if (t.path.size() == 2 && !index.contains(t.path[0]) && !is_service(s, t.path[0]) && !is_user(s, t.path[0])) {
                    add(act.variables, t.path[0] + "." + t.path[1]);
                    if (a.kind == ActionSpec::Kind::ret && !act.location) act.location = t.path[0];
                }
            };
            for (auto& k : h.kids)
                if (k.kind == Hml::Kind::data || k.kind == Hml::Kind::conjunction) w.hml(k);
        };
        v.spec(s);
    }

    // the candidates: the logical filter (the location), then the costs
    onto::DiceDistance dice;
    std::map<std::string, onto::Ontology> ontologies;
    for (const auto& o : s.ontologies) ontologies.emplace(o.name, onto::Ontology::parse(o.text));
    const double threshold = s.threshold ? *s.threshold : 1.0;
    for (std::size_t i = 0; i < out.activities.size(); ++i) {
        const Activity& a = out.activities[i];
        std::vector<Candidate> cs;
        for (std::size_t k = 0; k < s.services.size(); ++k) {
            const Service& sv = s.services[k];
            if (a.location && sv.location != *a.location) continue;
            Candidate c;
            c.service = k;
            double best = 0;
            for (const auto& o : objects(a.name))
                for (const auto& w : words(sv.name)) best = std::max(best, onto::dice_bigram(o, w));
            c.name_cost = 1.0 - best;
            // the hub concept: the activity and its data, aligned with the service's ontology
            if (sv.ontology && ontologies.contains(*sv.ontology)) {
                onto::ConceptDecl concept_;
                concept_.name = a.name;
                std::set<std::string> seen;
                auto field = [&](const std::string& f) {
                    if (f == "result" || !seen.insert(f).second) return;
                    concept_.fields.push_back(onto::FieldDecl{f, false, onto::NativeType::INTEGER, ""});
                };
                for (const auto& d : a.data) field(d);
                for (const auto& q : a.variables) field(q.substr(q.find('.') + 1));
                if (!concept_.fields.empty()) {
                    try {
                        const auto hub = onto::Ontology::assemble("hub", {concept_});
                        onto::OntologyAlignment al(hub, ontologies.at(*sv.ontology), dice);
                        const auto res = al.run();
                        if (const auto t = res.of(a.name); t && std::isfinite(t->score)) {
                            // the alignment's cost: concept distance + mean field cost + unmatched fields,
                            // normalised by the hub concept's fields (plus its name)
                            c.hub_cost = t->score / static_cast<double>(concept_.fields.size() + 1);
                        }
                    } catch (const std::exception&) {
                    }
                }
            }
            cs.push_back(c);
        }
        std::sort(cs.begin(), cs.end(), [](const Candidate& x, const Candidate& y) { return x.cost() < y.cost(); });
        if (cs.empty()) out.failures.push_back(Failure{Failure::Kind::no_candidate, i});
        else if (cs.front().cost() > threshold) out.failures.push_back(Failure{Failure::Kind::over_threshold, i});
        // only the candidates within the threshold
        std::erase_if(cs, [&](const Candidate& c) { return c.cost() > threshold; });
        out.candidates.push_back(std::move(cs));
    }
    if (!out.failures.empty()) return out;

    // the placements: every combination (pruned to the cheapest few per activity when too many)
    std::size_t per = out.candidates.empty() ? 0 : 64;
    auto count = [&] {
        double n = 1;
        for (const auto& c : out.candidates) n *= static_cast<double>(std::min(c.size(), per));
        return n;
    };
    while (per > 1 && count() > 200000) --per;
    std::vector<Assignment> all;
    std::vector<std::size_t> pick(out.activities.size(), 0);
    std::set<std::size_t> declared_empty;
    for (std::size_t k = 0; k < s.services.size(); ++k)
        if (s.services[k].functions.empty()) declared_empty.insert(k);
    std::function<void(std::size_t)> go = [&](std::size_t i) {
        if (i == out.activities.size()) {
            Assignment a;
            std::map<std::size_t, std::size_t> load;
            for (std::size_t j = 0; j < pick.size(); ++j) {
                const auto& c = out.candidates[j][pick[j]];
                a.service.push_back(c.service);
                a.cost += c.cost();
                ++load[c.service];
            }
            for (const auto k : declared_empty)
                if (!load.contains(k)) ++a.dead;
            for (const auto& [k, n] : load) a.shared += n - 1;
            all.push_back(std::move(a));
            return;
        }
        for (std::size_t c = 0; c < std::min(out.candidates[i].size(), per); ++c) {
            pick[i] = c;
            go(i + 1);
        }
    };
    go(0);
    std::stable_sort(all.begin(), all.end(), [](const Assignment& x, const Assignment& y) {
        if (x.dead != y.dead) return x.dead < y.dead;
        if (x.shared != y.shared) return x.shared < y.shared;
        return x.cost < y.cost;
    });
    if (all.size() > limit) all.resize(limit);
    out.ranked = std::move(all);
    return out;
}

Specification apply(const Specification& s0, const std::vector<Activity>& activities, const Assignment& a) {
    Specification s = s0;
    std::map<std::string, std::string> to;  // activity ↦ S.f
    for (std::size_t i = 0; i < activities.size(); ++i) {
        std::string f = activities[i].verb();
        // two activities with the same verb in one service: the whole name
        for (std::size_t j = 0; j < activities.size(); ++j)
            if (j != i && a.service[j] == a.service[i] && activities[j].verb() == f) f = activities[i].name;
        to[activities[i].name] = s.services[a.service[i]].name + "." + f;
    }
    Visitor v;
    v.endpoint = [&](std::string& e, bool) {
        if (to.contains(e)) e = to.at(e);
    };
    v.target = [&](Target& t) {
        if (t.path.size() >= 2 && to.contains(t.path[0])) {  // (a.x; a.p.F: a field of a record p)
            const std::string q = to.at(t.path[0]);
            std::vector<std::string> path{q.substr(0, q.find('.')), q.substr(q.find('.') + 1)};
            path.insert(path.end(), t.path.begin() + 1, t.path.end());
            t.path = path;
            t.name = t.path[0];
            t.field = t.path[1];
        }
    };
    v.spec(s);
    for (auto& i : s.intents)
        if (i.service.empty() && to.contains(i.function)) {
            const std::string q = to.at(i.function);
            i.service = q.substr(0, q.find('.'));
            i.function = q.substr(q.find('.') + 1);
        }
    infer_ontologies(s);
    return s;
}

std::string Placement::to_string(const Specification& in) const {
    std::ostringstream o;
    for (std::size_t i = 0; i < activities.size(); ++i) {
        const auto& a = activities[i];
        o << "  activity " << a.name << (a.entry ? " (a user's)" : "") << ": data {";
        for (std::size_t k = 0; k < a.data.size(); ++k) o << (k ? ", " : "") << a.data[k];
        o << "}, variables {";
        for (std::size_t k = 0; k < a.variables.size(); ++k) o << (k ? ", " : "") << a.variables[k];
        o << "}" << (a.location ? ", at " + *a.location : std::string()) << "\n    candidates:";
        if (i < candidates.size())
            for (const auto& c : candidates[i]) {
                char buf[96];
                std::snprintf(buf, sizeof buf, " %s %.3f (name %.3f, hub %s)", in.services[c.service].name.c_str(), c.cost(), c.name_cost,
                              c.hub_cost ? std::to_string(*c.hub_cost).substr(0, 5).c_str() : "-");
                o << buf;
            }
        o << "\n";
    }
    for (std::size_t t = 0; t < attempts.size(); ++t) {
        const auto& at = attempts[t];
        o << "  placement " << t + 1 << ":";
        for (std::size_t i = 0; i < activities.size(); ++i) o << " " << activities[i].name << "→" << in.services[at.assignment.service[i]].name;
        char buf[96];
        std::snprintf(buf, sizeof buf, "  (dead services %zu, shared %zu, cost %.3f): ", at.assignment.dead, at.assignment.shared, at.assignment.cost);
        o << buf << (at.certified ? "certified" : "not certified") << (chosen && *chosen == t ? "  -- chosen" : "") << "\n";
        for (const auto& e : at.errors) o << "      " << e << "\n";
    }
    for (const auto& f : failures) o << "  FAILED: " << f.to_string(activities) << "\n";
    return o.str();
}

}  // namespace spec::place
