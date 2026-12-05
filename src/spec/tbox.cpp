// formallogic -- the TBox reasoner: finite model finding with CaDiCaL.
// GNU GPL v3 or later (see COPYING).
#include "spec/tbox.hpp"
#include "spec/lrat.hpp"

#include <cadical.hpp>

#include <algorithm>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>

namespace spec {

std::string DLRole::to_string() const { return (inverse ? "inverse \"" : "\"") + name + "\""; }

std::string DLConcept::to_string() const {
    auto filler = [&] { return kids.empty() ? std::string() : " . " + kids[0].to_string(); };
    auto join = [&](const char* op) {
        std::string s;
        for (const auto& k : kids) s += (s.empty() ? "" : std::string(" ") + op + " ") + k.to_string();
        return "(" + s + ")";
    };
    switch (kind) {
        case Kind::top: return "top";
        case Kind::bottom: return "bottom";
        case Kind::name: return "\"" + name + "\"";
        case Kind::negation: return "not " + kids[0].to_string();
        case Kind::conjunction: return join("and");
        case Kind::disjunction: return join("or");
        case Kind::some: return "some " + role.to_string() + filler();
        case Kind::only: return "only " + role.to_string() + filler();
        case Kind::atleast: return "atleast " + std::to_string(n) + " " + role.to_string() + filler();
        case Kind::atmost: return "atmost " + std::to_string(n) + " " + role.to_string() + filler();
        case Kind::exactly: return "exactly " + std::to_string(n) + " " + role.to_string() + filler();
        case Kind::values: {
            std::string s;
            for (const auto& v : values) s += (s.empty() ? "" : ", ") + (v.number ? v.text : "\"" + v.text + "\"");
            return "{" + s + "}";
        }
        case Kind::datatype: return onto::to_string(type);
    }
    return "";
}

std::string Axiom::to_string() const {
    auto roles_ = [&](std::size_t from, std::size_t to, const char* sep) {
        std::string s;
        for (std::size_t i = from; i < to; ++i) s += (i > from ? sep : "") + roles[i].to_string();
        return s;
    };
    switch (kind) {
        case Kind::sub: return concepts[0].to_string() + " sub " + concepts[1].to_string();
        case Kind::equiv: return concepts[0].to_string() + " equiv " + concepts[1].to_string();
        case Kind::disjoint: {
            std::string s = "disjoint ";
            for (std::size_t i = 0; i < concepts.size(); ++i) s += (i ? ", " : "") + concepts[i].to_string();
            return s;
        }
        case Kind::functional: return "functional " + roles[0].to_string();
        case Kind::irreflexive: return "irreflexive " + roles[0].to_string();
        case Kind::disjoint_roles: return "disjointroles " + roles_(0, 2, ", ");
        case Kind::role_inclusion: return roles_(0, roles.size() - 1, " then ") + " subrole " + roles.back().to_string();
        case Kind::key: return "key " + concepts[0].to_string() + " (" + roles_(0, roles.size(), ", ") + ")";
        case Kind::entails: return "entails " + concepts[0].to_string() + " sub " + concepts[1].to_string();
        case Kind::model: return "witness " + concepts[0].to_string();
    }
    return "";
}

namespace tbox {

std::string Model::to_string() const {
    std::ostringstream o;
    for (std::size_t i = 0; i < size; ++i) {
        o << "#" << i << ":";
        if (concepts[i].empty()) o << " (no named concept)";
        for (const auto& c : concepts[i]) o << " \"" << c << "\"";
        for (const auto& e : edges)
            if (e.from == i) o << ", \"" << e.role << "\" #" << e.to;
        for (const auto& d : data)
            if (d.from == i) o << ", \"" << d.role << "\" " << d.value;
        if (i + 1 < size) o << "; ";
    }
    return o.str();
}

namespace {

DLConcept name_(const std::string& n) {
    DLConcept c;
    c.kind = DLConcept::Kind::name;
    c.name = n;
    return c;
}
DLConcept with_role(DLConcept::Kind k, const std::string& role, std::size_t n, std::optional<DLConcept> filler) {
    DLConcept c;
    c.kind = k;
    c.role.name = role;
    c.n = n;
    if (filler) c.kids.push_back(*filler);
    return c;
}
DLConcept typ(onto::NativeType t) {
    DLConcept c;
    c.kind = DLConcept::Kind::datatype;
    c.type = t;
    return c;
}
Axiom sub(DLConcept a, DLConcept b) {
    Axiom x;
    x.kind = Axiom::Kind::sub;
    x.concepts = {std::move(a), std::move(b)};
    return x;
}

/// Whether a concept is a data range (its values are literals), as the filler of a data role.
bool is_range(const DLConcept& c) {
    switch (c.kind) {
        case DLConcept::Kind::values:
        case DLConcept::Kind::datatype: return true;
        case DLConcept::Kind::negation:
        case DLConcept::Kind::conjunction:
        case DLConcept::Kind::disjunction:
            for (const auto& k : c.kids)
                if (is_range(k)) return true;
            return false;
        default: return false;
    }
}

/// The value domain: the literals, and fresh values of each type.
struct Value {
    std::string text;
    onto::NativeType type;
    bool fresh;
};

onto::NativeType literal_type(const DLLiteral& l) {
    if (!l.number) return onto::NativeType::STRING;
    return l.text.find('.') == std::string::npos ? onto::NativeType::INTEGER : onto::NativeType::DOUBLE;
}

class Encoder {
public:
    Encoder(std::size_t n, const std::vector<Value>& values, const std::map<std::string, bool>& data_role)
        : n_(n), values_(values), data_role_(data_role) {
        solver_ = std::make_unique<CaDiCaL::Solver>();
        solver_->set("quiet", 1);
        proof_ = std::make_unique<lrat::Online>();
        proof_->connect(*solver_);
        true_ = fresh();
        clause({true_});
    }

    int fresh() { return ++vars_; }
    void clause(std::vector<int> c) {
        proof_->add(c);
        for (int l : c) solver_->add(l);
        solver_->add(0);
    }
    /// the solver's proof, checked as it derives it: "no model" is believed only when it checks
    lrat::Online& proof() { return *proof_; }
    int T() const { return true_; }
    int F() const { return -true_; }

    int atomic(const std::string& c, std::size_t i) {
        auto& v = atoms_[c];
        if (v.empty())
            for (std::size_t k = 0; k < n_; ++k) v.push_back(fresh());
        return v[i];
    }
    /// r(i, j) for an object role (inverse: r(j, i)).
    int object(const DLRole& r, std::size_t i, std::size_t j) {
        if (data(r.name)) throw std::invalid_argument("\"" + r.name + "\" is a data role, used as an object role");
        auto& m = roles_[r.name];
        if (m.empty())
            for (std::size_t a = 0; a < n_ * n_; ++a) m.push_back(fresh());
        return r.inverse ? m[j * n_ + i] : m[i * n_ + j];
    }
    /// d(i, v) for a data role.
    int datum(const DLRole& r, std::size_t i, std::size_t v) {
        if (r.inverse) throw std::invalid_argument("\"" + r.name + "\" is a data role: it has no inverse");
        auto& m = data_[r.name];
        if (m.empty())
            for (std::size_t a = 0; a < n_ * values_.size(); ++a) m.push_back(fresh());
        return m[i * values_.size() + v];
    }
    bool data(const std::string& role) const {
        auto it = data_role_.find(role);
        return it != data_role_.end() && it->second;
    }

    int AND(const std::vector<int>& xs) {
        const int x = fresh();
        std::vector<int> back{x};
        for (int y : xs) {
            clause({-x, y});
            back.push_back(-y);
        }
        clause(back);
        return x;
    }
    int OR(const std::vector<int>& xs) {
        std::vector<int> neg;
        for (int y : xs) neg.push_back(-y);
        return -AND(neg);
    }
    /// At least k of xs (a sequential counter, both directions).
    int atleast(const std::vector<int>& xs, std::size_t k) {
        if (k == 0) return T();
        if (k > xs.size()) return F();
        // c[m]: at least m of the first j
        std::vector<int> c(k + 1, F());
        c[0] = T();
        for (int x : xs) {
            std::vector<int> d(k + 1, F());
            d[0] = T();
            for (std::size_t m = 1; m <= k; ++m) d[m] = OR({c[m], AND({x, c[m - 1]})});
            c = d;
        }
        return c[k];
    }

    /// The truth of a concept at individual i.
    int holds_at(const DLConcept& c, std::size_t i) {
        const auto key = c.to_string() + "@" + std::to_string(i);
        if (auto it = memo_.find(key); it != memo_.end()) return it->second;
        const int out = make(c, i);
        memo_[key] = out;
        return out;
    }

    /// The truth of a data range at value v (a constant).
    bool range(const DLConcept& c, std::size_t v) const {
        switch (c.kind) {
            case DLConcept::Kind::top: return true;
            case DLConcept::Kind::bottom: return false;
            case DLConcept::Kind::datatype: return values_[v].type == c.type;
            case DLConcept::Kind::values:
                for (const auto& l : c.values)
                    if (!values_[v].fresh && values_[v].text == l.text && values_[v].type == literal_type(l)) return true;
                return false;
            case DLConcept::Kind::negation: return !range(c.kids[0], v);
            case DLConcept::Kind::conjunction:
                for (const auto& k : c.kids)
                    if (!range(k, v)) return false;
                return true;
            case DLConcept::Kind::disjunction:
                for (const auto& k : c.kids)
                    if (range(k, v)) return true;
                return false;
            default: throw std::invalid_argument(c.to_string() + " is not a data range");
        }
    }

    /// The fillers of a role restriction at i: "j is an r-filler satisfying the filler concept".
    std::vector<int> fillers(const DLConcept& c, std::size_t i) {
        std::vector<int> out;
        const bool has = !c.kids.empty();
        if (data(c.role.name)) {
            for (std::size_t v = 0; v < values_.size(); ++v)
                if (!has || range(c.kids[0], v)) out.push_back(datum(c.role, i, v));
        } else {
            for (std::size_t j = 0; j < n_; ++j)
                out.push_back(has ? AND({object(c.role, i, j), holds_at(c.kids[0], j)}) : object(c.role, i, j));
        }
        return out;
    }

    CaDiCaL::Solver& solver() { return *solver_; }
    const std::map<std::string, std::vector<int>>& atoms() const { return atoms_; }
    const std::map<std::string, std::vector<int>>& roles() const { return roles_; }
    const std::map<std::string, std::vector<int>>& data_roles() const { return data_; }
    std::size_t size() const { return n_; }
    const std::vector<Value>& values() const { return values_; }

private:
    std::size_t n_;
    const std::vector<Value>& values_;
    const std::map<std::string, bool>& data_role_;
    std::unique_ptr<CaDiCaL::Solver> solver_;
    std::unique_ptr<lrat::Online> proof_;  ///< (after the solver: destroyed first, disconnecting itself)
    int vars_ = 0, true_ = 0;
    std::map<std::string, std::vector<int>> atoms_, roles_, data_;
    std::map<std::string, int> memo_;

    int make(const DLConcept& c, std::size_t i) {
        switch (c.kind) {
            case DLConcept::Kind::top: return T();
            case DLConcept::Kind::bottom: return F();
            case DLConcept::Kind::name: return atomic(c.name, i);
            case DLConcept::Kind::negation: return -holds_at(c.kids[0], i);
            case DLConcept::Kind::conjunction:
            case DLConcept::Kind::disjunction: {
                std::vector<int> xs;
                for (const auto& k : c.kids) xs.push_back(holds_at(k, i));
                return c.kind == DLConcept::Kind::conjunction ? AND(xs) : OR(xs);
            }
            case DLConcept::Kind::some: return OR(fillers(c, i));
            case DLConcept::Kind::only: {
                // every r-filler satisfies the filler: no filler of its negation
                DLConcept neg = c;
                neg.kind = DLConcept::Kind::some;
                if (!neg.kids.empty()) {
                    DLConcept k;
                    k.kind = DLConcept::Kind::negation;
                    k.kids.push_back(c.kids[0]);
                    neg.kids[0] = k;
                } else {
                    return T();
                }
                return -OR(fillers(neg, i));
            }
            case DLConcept::Kind::atleast: return atleast(fillers(c, i), c.n);
            case DLConcept::Kind::atmost: return -atleast(fillers(c, i), c.n + 1);
            case DLConcept::Kind::exactly: {
                const auto f = fillers(c, i);
                return AND({atleast(f, c.n), -atleast(f, c.n + 1)});
            }
            case DLConcept::Kind::values:
            case DLConcept::Kind::datatype:
                throw std::invalid_argument(c.to_string() + ": a data range where a concept is expected");
        }
        return T();
    }
};

void collect_names(const DLConcept& c, std::set<std::string>& names) {
    if (c.kind == DLConcept::Kind::name) names.insert(c.name);
    for (const auto& k : c.kids) collect_names(k, names);
}
void collect_roles(const DLConcept& c, std::map<std::string, std::set<bool>>& usage) {
    if (c.kind == DLConcept::Kind::some || c.kind == DLConcept::Kind::only || c.kind == DLConcept::Kind::atleast ||
        c.kind == DLConcept::Kind::atmost || c.kind == DLConcept::Kind::exactly) {
        auto& u = usage[c.role.name];
        if (!c.kids.empty()) u.insert(is_range(c.kids[0]));
    }
    for (const auto& k : c.kids) collect_roles(k, usage);
}

}  // namespace

Reasoner::Reasoner(const std::vector<Axiom>& axioms, const std::vector<onto::Ontology>& ontologies, std::size_t bound)
    : axioms_(axioms), bound_(bound) {
    std::set<std::string> names;
    // the ontologies: their concepts, their fields as roles, and the implicit axioms
    for (const auto& o : ontologies)
        for (const auto& d : o.declarations()) {
            names.insert(d.name);
            for (const auto& f : d.fields) {
                const bool data = f.type.has_value();
                auto [it, fresh] = data_role_.emplace(f.name, data);
                if (!fresh && it->second != data)
                    throw std::invalid_argument("the field \"" + f.name + "\" is a data field in one concept and a concept in another");
                if (data) {
                    type_of_[f.name] = *f.type;
                    implicit_.push_back(sub(name_(d.name), with_role(DLConcept::Kind::only, f.name, 0, typ(*f.type))));
                } else {
                    names.insert(f.target);
                    implicit_.push_back(sub(name_(d.name), with_role(DLConcept::Kind::only, f.name, 0, name_(f.target))));
                }
                if (!f.list) implicit_.push_back(sub(name_(d.name), with_role(DLConcept::Kind::atmost, f.name, 1, std::nullopt)));
            }
        }
    // the TBox: names, and the kind of the roles only it names
    std::map<std::string, std::set<bool>> usage;
    for (const auto& a : axioms_) {
        for (const auto& c : a.concepts) {
            collect_names(c, names);
            collect_roles(c, usage);
        }
        for (const auto& r : a.roles) usage[r.name];
    }
    for (const auto& [role, u] : usage) {
        if (u.size() > 1) throw std::invalid_argument("the role \"" + role + "\" has both data ranges and concepts as fillers");
        const bool data = u.size() == 1 && *u.begin();
        auto [it, fresh] = data_role_.emplace(role, data);
        if (!fresh && !u.empty() && it->second != data)
            throw std::invalid_argument("the role \"" + role + "\" is a " + (it->second ? "data" : "object") +
                                        " field of the ontologies, used with a " + (data ? "data range" : "concept"));
    }
    names_.assign(names.begin(), names.end());
}

std::vector<std::string> Reasoner::concept_names() const { return names_; }

std::optional<Model> Reasoner::solve(const std::optional<DLConcept>& instance) const {
    // the values: the literals of the axioms, and fresh ones of every type in use
    std::vector<Value> values;
    std::set<std::pair<std::string, int>> seen;
    std::set<onto::NativeType> types;
    std::function<void(const DLConcept&)> lits = [&](const DLConcept& c) {
        for (const auto& l : c.values) {
            const auto t = literal_type(l);
            types.insert(t);
            if (seen.insert({l.text, static_cast<int>(t)}).second) values.push_back({l.text, t, false});
        }
        if (c.kind == DLConcept::Kind::datatype) types.insert(c.type);
        for (const auto& k : c.kids) lits(k);
    };
    std::vector<const Axiom*> all;
    for (const auto& a : implicit_) all.push_back(&a);
    for (const auto& a : axioms_)
        if (a.kind != Axiom::Kind::entails && a.kind != Axiom::Kind::model) all.push_back(&a);
    for (const auto* a : all)
        for (const auto& c : a->concepts) lits(c);
    if (instance) lits(*instance);
    for (const auto& [r, t] : type_of_) types.insert(t);
    for (std::size_t n = 1; n <= bound_; ++n) {
        std::vector<Value> vs = values;
        for (auto t : types)
            for (std::size_t k = 0; k <= n; ++k)
                vs.push_back({std::string("a ") + onto::to_string(t) + " #" + std::to_string(k), t, true});
        Encoder e(n, vs, data_role_);
        auto each = [&](const std::function<void(std::size_t)>& f) {
            for (std::size_t i = 0; i < n; ++i) f(i);
        };
        for (const auto* a : all) {
            switch (a->kind) {
                case Axiom::Kind::sub:
                    each([&](std::size_t i) { e.clause({-e.holds_at(a->concepts[0], i), e.holds_at(a->concepts[1], i)}); });
                    break;
                case Axiom::Kind::equiv:
                    each([&](std::size_t i) {
                        const int x = e.holds_at(a->concepts[0], i), y = e.holds_at(a->concepts[1], i);
                        e.clause({-x, y});
                        e.clause({x, -y});
                    });
                    break;
                case Axiom::Kind::disjoint:
                    each([&](std::size_t i) {
                        for (std::size_t p = 0; p < a->concepts.size(); ++p)
                            for (std::size_t q = p + 1; q < a->concepts.size(); ++q)
                                e.clause({-e.holds_at(a->concepts[p], i), -e.holds_at(a->concepts[q], i)});
                    });
                    break;
                case Axiom::Kind::functional:
                    if (!a->roles[0].inverse) {  // at most one r-successor (or value)
                        each([&](std::size_t i) {
                            e.clause({-e.holds_at(with_role(DLConcept::Kind::atleast, a->roles[0].name, 2, std::nullopt), i)});
                        });
                    } else {  // at most one r-predecessor
                        each([&](std::size_t j) {
                            std::vector<int> preds;
                            for (std::size_t i = 0; i < n; ++i) preds.push_back(e.object(DLRole{a->roles[0].name, false}, i, j));
                            e.clause({-e.atleast(preds, 2)});
                        });
                    }
                    break;
                case Axiom::Kind::irreflexive:
                    each([&](std::size_t i) { e.clause({-e.object(a->roles[0], i, i)}); });
                    break;
                case Axiom::Kind::disjoint_roles: {
                    const bool data = e.data(a->roles[0].name);
                    if (data != e.data(a->roles[1].name)) throw std::invalid_argument("disjointroles: a data and an object role");
                    each([&](std::size_t i) {
                        if (data) {
                            for (std::size_t v = 0; v < vs.size(); ++v)
                                e.clause({-e.datum(a->roles[0], i, v), -e.datum(a->roles[1], i, v)});
                        } else {
                            for (std::size_t j = 0; j < n; ++j)
                                e.clause({-e.object(a->roles[0], i, j), -e.object(a->roles[1], i, j)});
                        }
                    });
                    break;
                }
                case Axiom::Kind::role_inclusion: {
                    const auto& r = a->roles;
                    const DLRole target = r.back();
                    if (e.data(target.name)) {
                        if (r.size() != 2) throw std::invalid_argument("a chain into a data role");
                        each([&](std::size_t i) {
                            for (std::size_t v = 0; v < vs.size(); ++v) e.clause({-e.datum(r[0], i, v), e.datum(target, i, v)});
                        });
                        break;
                    }
                    // r1 ∘ … ∘ rk ⊑ s: every path of the chain implies s
                    const std::size_t k = r.size() - 1;
                    std::vector<std::size_t> path(k + 1, 0);
                    std::function<void(std::size_t)> walk = [&](std::size_t d) {
                        if (d == k + 1) {
                            std::vector<int> c;
                            for (std::size_t s = 0; s < k; ++s) c.push_back(-e.object(r[s], path[s], path[s + 1]));
                            c.push_back(e.object(target, path[0], path[k]));
                            e.clause(c);
                            return;
                        }
                        for (std::size_t x = 0; x < n; ++x) {
                            path[d] = x;
                            walk(d + 1);
                        }
                    };
                    walk(0);
                    break;
                }
                case Axiom::Kind::key: {
                    // two instances agreeing on every key role are the same individual
                    for (std::size_t i = 0; i < n; ++i)
                        for (std::size_t j = i + 1; j < n; ++j) {
                            std::vector<int> agree{e.holds_at(a->concepts[0], i), e.holds_at(a->concepts[0], j)};
                            for (const auto& r : a->roles) {
                                std::vector<int> share;
                                if (e.data(r.name)) {
                                    for (std::size_t v = 0; v < vs.size(); ++v)
                                        share.push_back(e.AND({e.datum(r, i, v), e.datum(r, j, v)}));
                                } else {
                                    for (std::size_t x = 0; x < n; ++x)
                                        share.push_back(e.AND({e.object(r, i, x), e.object(r, j, x)}));
                                }
                                agree.push_back(e.OR(share));
                            }
                            e.clause({-e.AND(agree)});
                        }
                    break;
                }
                default: break;
            }
        }
        // fresh values are distinct individuals' values: none is shared beyond what the axioms need
        if (instance) e.clause({e.holds_at(*instance, 0)});
        if (const int r = e.solver().solve(); r != 10) {
            // "no model of n individuals" is believed only with a checked proof (spec/lrat.hpp)
            const auto proof = r == 20 ? e.proof().conclude(e.solver()) : lrat::Check{false, 0, "the solver gave no answer"};
            if (!proof.ok)
                throw std::runtime_error("no model of " + std::to_string(n) + " individuals, but its proof does not check: " + proof.error);
            ++proofs_;
            lemmas_ += proof.lemmas;
            continue;
        }
        // a subset-minimal model: no fact (an individual in a concept, a role edge, a value) can be dropped
        // while keeping the others as they are -- the witness shows what is needed, not what is allowed
        std::vector<int> facts;
        for (const auto* group : {&e.atoms(), &e.roles(), &e.data_roles()})
            for (const auto& [k, v] : *group) facts.insert(facts.end(), v.begin(), v.end());
        for (int pass = 0; pass < 2; ++pass) {
            std::vector<int> off, on;
            for (int f : facts) (e.solver().val(f) > 0 ? on : off).push_back(f);
            for (int t : on) {
                if (e.solver().val(t) <= 0) {
                    off.push_back(t);
                    continue;
                }
                for (int f : off) e.solver().assume(-f);
                e.solver().assume(-t);
                if (e.solver().solve() == 10) {
                    off.clear();
                    for (int f : facts)
                        if (e.solver().val(f) <= 0) off.push_back(f);
                } else {
                    // restore a model with the current facts
                    for (int f : off) e.solver().assume(-f);
                    e.solver().solve();
                }
            }
        }
        Model m;
        m.size = n;
        m.concepts.resize(n);
        auto val = [&](int lit) { return e.solver().val(lit) > 0; };
        for (const auto& [c, v] : e.atoms())
            for (std::size_t i = 0; i < n; ++i)
                if (val(v[i])) m.concepts[i].push_back(c);
        for (const auto& [r, v] : e.roles())
            for (std::size_t i = 0; i < n; ++i)
                for (std::size_t j = 0; j < n; ++j)
                    if (val(v[i * n + j])) m.edges.push_back({i, r, j});
        for (const auto& [r, v] : e.data_roles())
            for (std::size_t i = 0; i < n; ++i)
                for (std::size_t x = 0; x < vs.size(); ++x)
                    if (val(v[i * vs.size() + x]))
                        m.data.push_back({i, r, vs[x].fresh ? vs[x].text : (vs[x].type == onto::NativeType::STRING ? "\"" + vs[x].text + "\"" : vs[x].text)});
        return m;
    }
    return std::nullopt;
}

std::optional<Model> Reasoner::consistent() const { return solve(std::nullopt); }

std::optional<Model> Reasoner::satisfiable(const DLConcept& c) const { return solve(c); }

bool Reasoner::entails(const DLConcept& c, const DLConcept& d) const {
    DLConcept counter;
    counter.kind = DLConcept::Kind::conjunction;
    DLConcept nd;
    nd.kind = DLConcept::Kind::negation;
    nd.kids.push_back(d);
    counter.kids = {c, nd};
    return !solve(counter).has_value();
}

TBoxReport reason(const Specification& s) {
    TBoxReport r;
    if (s.tbox.empty()) return r;
    r.present = true;
    r.bound = s.tbox_bound;
    try {
        std::vector<onto::Ontology> os;
        for (const auto& o : s.ontologies) os.push_back(onto::Ontology::parse(o.text));
        const Reasoner reasoner(s.tbox, os, s.tbox_bound);
        for (const auto& a : s.tbox)
            if (a.kind != Axiom::Kind::entails && a.kind != Axiom::Kind::model) ++r.axioms;
        r.implicit = reasoner.implicit_axioms().size();
        struct Count {  // the proofs checked, however reason() returns
            TBoxReport& r;
            const Reasoner& q;
            ~Count() { r.proofs = q.proofs(), r.lemmas = q.lemmas(); }
        } count{r, reasoner};
        r.consistent = reasoner.consistent().has_value();
        if (!r.consistent) return r;
        for (const auto& n : reasoner.concept_names()) {
            DLConcept c;
            c.kind = DLConcept::Kind::name;
            c.name = n;
            if (!reasoner.satisfiable(c)) r.unsatisfiable.push_back(n);
        }
        for (const auto& a : s.tbox) {
            if (a.kind == Axiom::Kind::entails)
                r.entailments.emplace_back(a.concepts[0].to_string() + " sub " + a.concepts[1].to_string(),
                                           reasoner.entails(a.concepts[0], a.concepts[1]));
            if (a.kind == Axiom::Kind::model) {
                const auto m = reasoner.satisfiable(a.concepts[0]);
                r.models.emplace_back(a.concepts[0].to_string(),
                                      m ? m->to_string() : "none with at most " + std::to_string(s.tbox_bound) + " individuals");
            }
        }
    } catch (const std::exception& e) {
        r.errors.push_back(e.what());
    }
    return r;
}

}  // namespace tbox
}  // namespace spec

namespace spec::tbox {

std::optional<OntologyDecl> ontology_of_tbox(const Specification& s, const std::string& name) {
    if (s.tbox.empty()) return std::nullopt;
    struct Field {
        std::string type;  ///< INTEGER, STRING, … or CONCEPT "D"
        bool list = true;
    };
    std::vector<std::string> order;
    std::map<std::string, std::map<std::string, Field>> concepts;
    std::map<std::string, std::vector<std::string>> field_order;
    auto concept_ = [&](const std::string& c) {
        if (!concepts.contains(c)) {
            concepts[c];
            order.push_back(c);
        }
    };
    auto field = [&](const std::string& c, const std::string& f, const std::string& type, bool single) {
        concept_(c);
        auto& fs = concepts[c];
        if (!fs.contains(f)) {
            fs[f] = Field{type, !single};
            field_order[c].push_back(f);
        } else {
            if (single) fs[f].list = false;
            if (fs[f].type == "STRING" && type.rfind("CONCEPT", 0) == 0) fs[f].type = type;
        }
    };
    std::set<std::string> functional_inverse, functional;
    for (const auto& a : s.tbox)
        if (a.kind == Axiom::Kind::functional && !a.roles.empty()) (a.roles[0].inverse ? functional_inverse : functional).insert(a.roles[0].name);
    std::function<void(const std::string&, const DLConcept&)> restrict = [&](const std::string& c, const DLConcept& x) {
        switch (x.kind) {
            case DLConcept::Kind::name: concept_(x.name); return;
            case DLConcept::Kind::conjunction:
            case DLConcept::Kind::disjunction:
                for (const auto& k : x.kids) restrict(c, k);
                return;
            case DLConcept::Kind::some:
            case DLConcept::Kind::only:
            case DLConcept::Kind::atleast:
            case DLConcept::Kind::atmost:
            case DLConcept::Kind::exactly: {
                const bool single = ((x.kind == DLConcept::Kind::exactly || x.kind == DLConcept::Kind::atmost) && x.n <= 1) || functional.contains(x.role.name);
                std::string type = "STRING";
                std::optional<std::string> target;
                if (!x.kids.empty()) {
                    const DLConcept& f = x.kids[0];
                    if (f.kind == DLConcept::Kind::name) target = f.name;
                    else if (f.kind == DLConcept::Kind::datatype) type = onto::to_string(f.type);
                    else if (f.kind == DLConcept::Kind::values)
                        type = !f.values.empty() && f.values[0].number ? "DOUBLE" : "STRING";
                    else restrict(c, f);
                }
                if (target) concept_(*target);
                if (x.role.inverse) {
                    // ∃R⁻.D on C: D has R, valued in C
                    if (target) field(*target, x.role.name, "CONCEPT \"" + c + "\"", false);
                } else {
                    field(c, x.role.name, target ? "CONCEPT \"" + *target + "\"" : type, single);
                }
                return;
            }
            case DLConcept::Kind::values: return;
            default:
                for (const auto& k : x.kids) restrict(c, k);
                return;
        }
    };
    for (const auto& a : s.tbox) {
        switch (a.kind) {
            case Axiom::Kind::sub:
            case Axiom::Kind::equiv:
            case Axiom::Kind::entails: {
                if (a.concepts.size() < 2 || a.concepts[0].kind != DLConcept::Kind::name) {
                    for (const auto& x : a.concepts)
                        if (x.kind == DLConcept::Kind::name) concept_(x.name);
                    break;
                }
                const std::string& c = a.concepts[0].name;
                concept_(c);
                const DLConcept& r = a.concepts[1];
                auto isa = [&](const DLConcept& x) {
                    if (x.kind == DLConcept::Kind::name && a.kind != Axiom::Kind::entails) field(c, "isa", "CONCEPT \"" + x.name + "\"", true);
                };
                if (r.kind == DLConcept::Kind::conjunction)
                    for (const auto& k : r.kids) isa(k);
                else isa(r);
                restrict(c, r);
                break;
            }
            case Axiom::Kind::disjoint:
            case Axiom::Kind::model:
                for (const auto& x : a.concepts)
                    if (x.kind == DLConcept::Kind::name) concept_(x.name);
                break;
            case Axiom::Kind::key:
                if (!a.concepts.empty() && a.concepts[0].kind == DLConcept::Kind::name)
                    for (const auto& r : a.roles)
                        if (!r.inverse) field(a.concepts[0].name, r.name, "STRING", true);
                break;
            default: break;
        }
    }
    if (concepts.empty()) return std::nullopt;
    std::ostringstream o;
    o << "\"" << name << "\" {\n";
    for (const auto& c : order) {
        o << "  concept \"" << c << "\" {";
        for (const auto& f : field_order[c]) {
            const Field& d = concepts[c][f];
            o << " \"" << f << "\": " << (d.list ? "LIST " : "") << d.type;
        }
        o << " }\n";
    }
    o << "}";
    OntologyDecl d;
    d.name = name;
    d.text = o.str();
    return d;
}

}  // namespace spec::tbox

