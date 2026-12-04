// formallogic -- microservices with ontologies, function headers as concepts, discovery.
// GNU GPL v3 or later (see COPYING).
#include "onto/services.hpp"

#include <algorithm>
#include <functional>
#include <cmath>
#include <cmath>
#include <set>
#include <sstream>
#include <stdexcept>

namespace onto::svc {

// =========================================================================== statements

std::optional<nat> Record::field(const std::string& f) const {
    for (const auto& [n, r] : fields)
        if (n == f) return r;
    return std::nullopt;
}

SStm stm(amb::arch::Stm s) {
    SStm r;
    r.plain = std::move(s);
    return r;
}
SStm seq(std::vector<SStm> ss) {
    SStm r;
    r.kind = SStm::Kind::seq;
    r.kids = std::move(ss);
    return r;
}
SStm ite(BExpr b, SStm t, SStm f) {
    SStm r;
    r.kind = SStm::Kind::ite;
    r.cond = std::move(b);
    r.kids = {std::move(t), std::move(f)};
    return r;
}
SStm loop(BExpr b, SStm body) {
    SStm r;
    r.kind = SStm::Kind::loop;
    r.cond = std::move(b);
    r.kids = {std::move(body)};
    return r;
}
SStm atomic(SStm body) {
    SStm r;
    r.kind = SStm::Kind::atomic;
    r.kids = {std::move(body)};
    return r;
}
SStm call(std::optional<nat> x, std::string service, std::string function, std::vector<Value> args) {
    SStm r;
    r.kind = SStm::Kind::call;
    r.result = x;
    r.service = std::move(service);
    r.function = std::move(function);
    for (auto& v : args) r.args.push_back({{}, std::move(v)});
    return r;
}
SStm probe(std::optional<nat> x, std::string name, std::vector<Arg> args) {
    SStm r;
    r.kind = SStm::Kind::probe;
    r.result = x;
    r.function = std::move(name);
    r.args = std::move(args);
    return r;
}

std::string Discovery::to_string() const {
    std::ostringstream os;
    os << where << ": probe " << probe << " -> " << (chosen.empty() ? "(none)" : chosen);
    if (!chosen.empty()) {
        os << (exact ? " [exact match]" : " [discovered, alignment cost " + std::to_string(cost) + "]");
        os << " {";
        for (std::size_t i = 0; i < mapping.size(); ++i) os << (i ? ", " : "") << mapping[i].first << " -> " << mapping[i].second;
        os << "}";
    }
    for (const auto& c : candidates) os << "\n    " << c;
    return os.str();
}

double IdentifierEmbedding::normalised_distance(const std::string& l, const std::string& r) {
    auto words = [](std::string s) {
        std::replace(s.begin(), s.end(), '_', ' ');
        return s;
    };
    return inner_->normalised_distance(words(l), words(r));
}

// =========================================================================== declarations

void ServiceArchitecture::apply_machine(nat x, NativeType t) {
    mdf::Machine m = mdf::Machine::exact;
    if (exact_regs_.contains(x)) t = NativeType::STRING;
    if (machine_ && t == NativeType::INTEGER) m = mdf::Machine::int64;
    if (machine_ && t == NativeType::DOUBLE) m = mdf::Machine::binary64;
    arch_.machine(x, m);
}

void ServiceArchitecture::arithmetic(bool machine) {
    machine_ = machine;
    for (const auto& [x, t] : types_) apply_machine(x, t);
}

nat ServiceArchitecture::variable(const std::string& location, const std::string& name, std::optional<mdf::Number> init,
                                  std::optional<amb::arch::Interval> invariant, NativeType type, bool exact) {
    const nat x = arch_.variable(location, name, std::move(init), std::move(invariant), exact);
    types_[x] = type;
    apply_machine(x, type);
    return x;
}

void ServiceArchitecture::service(const std::string& name, const std::string& location, Ontology ontology) {
    if (!ontology.check_if_ok()) throw std::invalid_argument("service " + name + ": its ontology has cycles");
    arch_.component(name, location);
    services_.push_back({name, location, std::move(ontology), {}});
}

const ServiceArchitecture::Svc& ServiceArchitecture::svc(const std::string& name) const {
    for (const Svc& s : services_)
        if (s.name == name) return s;
    throw std::invalid_argument("unknown service " + name);
}

const Function& ServiceArchitecture::fn(const std::string& service, const std::string& name) const {
    for (const Function& f : svc(service).functions)
        if (f.name == name) return f;
    throw std::invalid_argument("unknown function " + service + "." + name);
}

const Ontology& ServiceArchitecture::ontology(const std::string& service) const { return svc(service).ontology; }

nat ServiceArchitecture::local(const std::string& service, const std::string& name, NativeType type) {
    const nat x = arch_.local(service, name);
    types_[x] = type;
    apply_machine(x, type);
    return x;
}

Record ServiceArchitecture::record(const std::string& service, const std::string& name, const std::string& concept_name) {
    const Concept* c = svc(service).ontology.find(concept_name);
    if (!c) throw std::invalid_argument("service " + service + ": no concept " + concept_name);
    Record r{service, name, concept_name, {}};
    for (const auto& [field, m] : c->mapping().entries()) {
        if (m.is_concept() || (as_list(m.type) == m.type && m.type != NativeType::WEEK)) continue;  // nested concepts, lists
        const nat x = arch_.local(service, name + "." + field);
        types_[x] = m.type;
        apply_machine(x, m.type);
        r.fields.emplace_back(field, x);
    }
    return r;
}

void ServiceArchitecture::define(const std::string& service, Function f) {
    svc(service);
    if (lowered_) throw std::logic_error("define after lower()");
    for (Svc& s : services_)
        if (s.name == service) {
            for (const Function& g : s.functions)
                if (g.name == f.name) throw std::invalid_argument("function " + service + "." + f.name + " already defined");
            s.functions.push_back(std::move(f));
        }
}

void ServiceArchitecture::client(const std::string& name, const std::string& service, const std::string& function,
                                 std::vector<amb::InputMode> modes, bool repeat) {
    clients_.push_back({name, service, function, std::move(modes), repeat});
}

std::optional<NativeType> ServiceArchitecture::type_of(nat x) const {
    auto it = types_.find(x);
    if (it == types_.end()) return std::nullopt;
    return it->second;
}

ConceptDecl ServiceArchitecture::header(const std::string& service, const std::string& function) const {
    const Function& f = fn(service, function);
    ConceptDecl d{f.name, {}};
    for (const auto& [pname, p] : f.params) {
        FieldDecl fd;
        fd.name = pname;
        if (const nat* x = std::get_if<nat>(&p)) fd.type = type_of(*x).value_or(NativeType::DOUBLE);
        else fd.target = std::get<Record>(p).concept_name;
        d.fields.push_back(fd);
    }
    if (f.result) {
        FieldDecl r;
        r.name = f.name + "_result";
        r.type = f.result_type.value_or(NativeType::DOUBLE);
        d.fields.push_back(r);
    }
    return d;
}

Ontology ServiceArchitecture::api_ontology(const std::string& service) const {
    const Svc& s = svc(service);
    std::vector<ConceptDecl> decls = s.ontology.declarations();
    for (const Function& f : s.functions) {
        if (s.ontology.find(f.name))
            throw std::invalid_argument("service " + service + ": function " + f.name + " has the name of a concept");
        decls.push_back(header(service, f.name));
    }
    return Ontology::assemble(s.ontology.name().empty() ? service : s.ontology.name(), decls);
}

Ontology ServiceArchitecture::header_ontology(const std::string& service) const {
    const Svc& s = svc(service);
    std::vector<ConceptDecl> decls;
    std::set<std::string> needed;
    for (const Function& f : s.functions) {
        if (s.ontology.find(f.name))
            throw std::invalid_argument("service " + service + ": function " + f.name + " has the name of a concept");
        const ConceptDecl h = header(service, f.name);
        for (const FieldDecl& fd : h.fields)
            if (!fd.type) needed.insert(fd.target);
        decls.push_back(h);
    }
    // the concepts referred to, transitively
    const auto domain = s.ontology.declarations();
    std::vector<std::string> todo(needed.begin(), needed.end());
    while (!todo.empty()) {
        const std::string c = todo.back();
        todo.pop_back();
        for (const ConceptDecl& d : domain)
            if (d.name == c)
                for (const FieldDecl& fd : d.fields)
                    if (!fd.type && needed.insert(fd.target).second) todo.push_back(fd.target);
    }
    for (const ConceptDecl& d : domain)
        if (needed.contains(d.name)) decls.push_back(d);
    return Ontology::assemble(s.ontology.name().empty() ? service : s.ontology.name(), decls);
}

const Alignment& ServiceArchitecture::alignment(const std::string& from, const std::string& to) {
    auto key = std::make_pair(from, to);
    auto it = alignments_.find(key);
    if (it != alignments_.end()) return it->second;
    OntologyAlignment al(svc(from).ontology, svc(to).ontology, *embedding_);
    return alignments_.emplace(key, al.run(true, true)).first->second;
}

NativeType ServiceArchitecture::value_type(const Value& v) const {
    if (std::holds_alternative<Record>(v)) return NativeType::CONCEPT;
    const Expr& e = std::get<Expr>(v);
    if (const auto* x = std::get_if<Expr::Var>(&e.node())) return type_of(x->id).value_or(NativeType::DOUBLE);
    return NativeType::DOUBLE;
}

// =========================================================================== lowering

std::vector<Expr> ServiceArchitecture::pass(const Svc& caller, const Function& f, const Svc& callee,
                                            const std::string& pname, const Param& p, const Value& v) {
    const std::string where = caller.name + "." + f.name;
    if (const nat* x = std::get_if<nat>(&p)) {
        (void)x;
        if (!std::holds_alternative<Expr>(v))
            throw std::invalid_argument(where + ": a record passed to the scalar parameter " + pname);
        return {std::get<Expr>(v)};
    }
    const Record& pr = std::get<Record>(p);
    if (!std::holds_alternative<Record>(v))
        throw std::invalid_argument(where + ": a scalar passed to the record parameter " + pname + " (" + pr.concept_name + ")");
    const Record& vr = std::get<Record>(v);
    std::vector<Expr> out;
    const bool same = caller.ontology.name() == callee.ontology.name() && vr.concept_name == pr.concept_name;
    RecordMapping rm{where, caller.ontology.name() + "." + vr.concept_name, callee.ontology.name() + "." + pr.concept_name, {}};
    if (same) {
        for (const auto& [field, reg] : pr.fields) {
            auto a = vr.field(field);
            if (!a) throw std::invalid_argument(where + ": record " + vr.name + " has no field " + field);
            out.push_back(mdf::Var(*a));
            rm.fields.emplace_back(field, field);
        }
    } else {
        // element correspondence through the alignment of the two ontologies
        const Alignment& al = alignment(caller.name, callee.name);
        std::optional<AlignmentToken> tok;
        for (const auto& c : al.concepts())
            if (c.src.concept_name == vr.concept_name && c.dst.concept_name == pr.concept_name) tok = c;
        if (!tok)
            throw std::invalid_argument(where + ": " + rm.from + " is not aligned with " + rm.to + " (parameter " + pname + ")");
        const auto fields = al.fields(*tok);
        for (const auto& [field, reg] : pr.fields) {
            std::optional<std::pair<double, std::string>> best;
            for (const auto& t : fields)
                if (t.dst.field == field && vr.field(t.src.field) && (!best || java::compare(t.score, best->first) < 0))
                    best = {t.score, t.src.field};
            if (!best)
                throw std::invalid_argument(where + ": no element correspondence for " + rm.to + "." + field + " (from " +
                                            rm.from + ")");
            out.push_back(mdf::Var(*vr.field(best->second)));
            rm.fields.emplace_back(field, best->second);
        }
    }
    mappings_.push_back(std::move(rm));
    return out;
}

amb::arch::Stm ServiceArchitecture::lower_call(const Svc& caller, const Function& f, std::optional<nat> x, const Svc& callee,
                                               const Function& g, const std::vector<std::optional<Value>>& by_param) {
    if (caller.name != callee.name && forbidden(caller.name, callee.name))
        throw std::invalid_argument("pathway forbidden: " + caller.name + "." + f.name + " calls " + callee.name + "." + g.name +
                                    " over the pruned connection " + caller.name + " -> " + callee.name);
    std::vector<Expr> args;
    for (std::size_t i = 0; i < g.params.size(); ++i) {
        if (!by_param[i])
            throw std::invalid_argument(caller.name + "." + f.name + ": no argument for " + g.params[i].first + " of " +
                                        callee.name + "." + g.name);
        auto part = pass(caller, f, callee, g.params[i].first, g.params[i].second, *by_param[i]);
        args.insert(args.end(), part.begin(), part.end());
    }
    if (x && !g.result) throw std::invalid_argument(caller.name + "." + f.name + ": " + callee.name + "." + g.name + " returns nothing");
    if (x) return amb::arch::call(*x, callee.name, g.name, args);
    return amb::arch::call(callee.name, g.name, args);
}

std::optional<amb::arch::Stm> ServiceArchitecture::discover(const SStm& s, const Svc& caller, const Function& f) {
    Discovery d;
    d.where = caller.name + "." + f.name;
    d.probe = s.function;
    std::set<std::string> arg_names;
    for (const Arg& a : s.args) {
        if (!arg_names.insert(a.name).second) throw std::invalid_argument(d.where + ": probe " + s.function + ": argument " + a.name + " twice");
    }
    // 1. an exact semantic match: same name, same argument names
    for (const Svc& sv : services_)
        for (const Function& g : sv.functions) {
            if (g.name != s.function || g.params.size() != s.args.size() || (s.result && !g.result)) continue;
            if (sv.name != caller.name && forbidden(caller.name, sv.name)) continue;
            std::set<std::string> pn;
            for (const auto& [n, p] : g.params) pn.insert(n);
            if (pn != arg_names) continue;
            std::vector<std::optional<Value>> by(g.params.size());
            for (std::size_t i = 0; i < g.params.size(); ++i)
                for (const Arg& a : s.args)
                    if (a.name == g.params[i].first) {
                        by[i] = a.value;
                        d.mapping.emplace_back(a.name, g.params[i].first);
                    }
            d.exact = true;
            d.cost = 0;
            d.chosen = sv.name + "." + g.name;
            resolved_[d.where].insert(d.chosen);
            auto out = lower_call(caller, f, s.result, sv, g, by);
            discoveries_.push_back(std::move(d));
            return out;
        }
    // 2. discovery: align the probe concept with each service's API ontology
    ConceptDecl pd{s.function, {}};
    if (caller.ontology.find(s.function))
        throw std::invalid_argument(d.where + ": the probe " + s.function + " has the name of a concept of " + caller.name);
    for (const Arg& a : s.args) {
        FieldDecl fd;
        fd.name = a.name;
        if (const Record* r = std::get_if<Record>(&a.value)) fd.target = r->concept_name;
        else fd.type = value_type(a.value);
        pd.fields.push_back(fd);
    }
    if (s.result) {
        FieldDecl r;
        r.name = s.function + "_result";
        r.type = type_of(*s.result).value_or(NativeType::DOUBLE);
        pd.fields.push_back(r);
    }
    std::vector<ConceptDecl> ld = caller.ontology.declarations();
    ld.push_back(pd);
    const Ontology left = Ontology::assemble(caller.ontology.name().empty() ? caller.name : caller.ontology.name(), ld);
    struct Cand {
        const Svc* sv;
        const Function* g;
        double cost;
        std::vector<std::optional<Value>> by;
        std::vector<std::pair<std::string, std::string>> mapping;
    };
    std::optional<Cand> best;
    for (const Svc& sv : services_) {
        if (sv.functions.empty()) continue;
        if (sv.name != caller.name && forbidden(caller.name, sv.name)) {
            d.candidates.push_back(sv.name + ": pruned (pathway " + caller.name + " -> " + sv.name + " forbidden)");
            continue;
        }
        const Ontology right = header_ontology(sv.name);
        OntologyAlignment al(left, right, *embedding_);
        const Alignment a = al.run(true, true);
        const auto tok = a.of(s.function);
        if (!tok) {
            d.candidates.push_back(sv.name + ": the probe is aligned with nothing");
            continue;
        }
        const Function* g = nullptr;
        for (const Function& h : sv.functions)
            if (h.name == tok->dst.concept_name) g = &h;
        if (!g) {
            d.candidates.push_back(sv.name + ": the probe is aligned with the concept " + tok->dst.concept_name + ", not a function");
            continue;
        }
        if (g == &f) {
            d.candidates.push_back(sv.name + "." + g->name + ": the caller itself");
            continue;
        }
        if (reaches(sv.name + "." + g->name, caller.name + "." + f.name)) {
            d.candidates.push_back(sv.name + "." + g->name + ": would make the calls recursive (it reaches " + d.where + ")");
            continue;
        }
        // assign arguments to parameters along the field correspondences, cheapest first
        std::vector<AlignmentToken> fs = a.fields(*tok);
        std::stable_sort(fs.begin(), fs.end(), [](const auto& x, const auto& y) { return java::compare(x.score, y.score) < 0; });
        std::vector<std::optional<Value>> by(g->params.size());
        std::set<std::string> used;
        std::vector<std::pair<std::string, std::string>> mapping;
        for (const auto& t : fs) {
            if (!arg_names.contains(t.src.field) || used.contains(t.src.field)) continue;
            for (std::size_t i = 0; i < g->params.size(); ++i)
                if (g->params[i].first == t.dst.field && !by[i]) {
                    for (const Arg& arg : s.args)
                        if (arg.name == t.src.field) by[i] = arg.value;
                    used.insert(t.src.field);
                    mapping.emplace_back(t.src.field, t.dst.field);
                }
        }
        std::string missing;
        for (std::size_t i = 0; i < g->params.size(); ++i)
            if (!by[i]) missing += (missing.empty() ? "" : ", ") + g->params[i].first;
        if (!missing.empty()) {
            d.candidates.push_back(sv.name + "." + g->name + ": no argument for " + missing);
            continue;
        }
        if (s.result && !g->result) {
            d.candidates.push_back(sv.name + "." + g->name + ": returns nothing");
            continue;
        }
        // records must be passable (element correspondence)
        try {
            const std::size_t before = mappings_.size();
            for (std::size_t i = 0; i < g->params.size(); ++i) pass(caller, f, sv, g->params[i].first, g->params[i].second, *by[i]);
            mappings_.resize(before);
        } catch (const std::invalid_argument& e) {
            d.candidates.push_back(sv.name + "." + g->name + ": " + e.what());
            continue;
        }
        if (std::isnan(tok->score)) {
            d.candidates.push_back(sv.name + "." + g->name + ": refused, alignment cost NaN");
            continue;
        }
        if (tok->score > max_cost_) {
            d.candidates.push_back(sv.name + "." + g->name + ": refused, alignment cost " + std::to_string(tok->score) +
                                   " above the threshold " + std::to_string(max_cost_));
            continue;
        }
        d.candidates.push_back(sv.name + "." + g->name + ": candidate, alignment cost " + std::to_string(tok->score));
        if (!best || java::compare(tok->score, best->cost) < 0) best = Cand{&sv, g, tok->score, by, mapping};
    }
    if (!best) {
        discoveries_.push_back(d);
        throw std::invalid_argument("integration refused, no viable alignment: " + d.to_string());
    }
    d.chosen = best->sv->name + "." + best->g->name;
    resolved_[d.where].insert(d.chosen);
    d.cost = best->cost;
    d.mapping = best->mapping;
    auto out = lower_call(caller, f, s.result, *best->sv, *best->g, best->by);
    discoveries_.push_back(std::move(d));
    return out;
}

namespace {

void direct_calls(const SStm& s, const std::string& svc, std::set<std::string>& out) {
    std::function<void(const amb::arch::Stm&)> plain = [&](const amb::arch::Stm& p) {
        if (p.kind == amb::arch::Stm::Kind::call) out.insert(p.component + "." + p.function);
        for (const auto& k : p.kids) plain(k);
    };
    if (s.kind == SStm::Kind::plain) plain(s.plain);
    if (s.kind == SStm::Kind::call) out.insert(s.service + "." + s.function);
    for (const SStm& k : s.kids) direct_calls(k, svc, out);
}

}  // namespace

bool ServiceArchitecture::reaches(const std::string& from, const std::string& target) const {
    // the calls known so far: direct calls, and the probes already resolved
    std::set<std::string> seen;
    std::vector<std::string> todo{from};
    while (!todo.empty()) {
        const std::string cur = todo.back();
        todo.pop_back();
        if (cur == target) return true;
        if (!seen.insert(cur).second) continue;
        const auto dot = cur.find('.');
        std::set<std::string> next;
        try {
            direct_calls(fn(cur.substr(0, dot), cur.substr(dot + 1)).body, cur.substr(0, dot), next);
        } catch (const std::invalid_argument&) {
        }
        if (auto it = resolved_.find(cur); it != resolved_.end()) next.insert(it->second.begin(), it->second.end());
        todo.insert(todo.end(), next.begin(), next.end());
    }
    return false;
}

amb::arch::Stm ServiceArchitecture::lower(const SStm& s, const Svc& caller, const Function& f) {
    // (the source line, kept)
    amb::arch::Stm out = lower_(s, caller, f);
    if (s.line > 0 && out.line == 0) out.line = s.line;
    return out;
}

amb::arch::Stm ServiceArchitecture::lower_(const SStm& s, const Svc& caller, const Function& f) {
    namespace A = amb::arch;
    switch (s.kind) {
        case SStm::Kind::plain: return s.plain;
        case SStm::Kind::seq: {
            std::vector<A::Stm> ks;
            for (const SStm& k : s.kids) ks.push_back(lower(k, caller, f));
            return A::seq(std::move(ks));
        }
        case SStm::Kind::ite: return A::ite(*s.cond, lower(s.kids[0], caller, f), lower(s.kids[1], caller, f));
        case SStm::Kind::loop: {
            A::Stm l = A::loop(*s.cond, lower(s.kids[0], caller, f));
            l.bound = s.bound;
            l.bound_args = s.bound_args;
            l.bound_reason = s.bound_reason;
            return l;
        }
        case SStm::Kind::atomic: return A::atomic(lower(s.kids[0], caller, f));
        case SStm::Kind::call: {
            const Svc& callee = svc(s.service);
            const Function& g = fn(s.service, s.function);
            if (g.params.size() != s.args.size())
                throw std::invalid_argument(caller.name + "." + f.name + ": wrong number of arguments to " + s.service + "." + s.function);
            std::vector<std::optional<Value>> by;
            for (const Arg& a : s.args) by.push_back(a.value);
            return lower_call(caller, f, s.result, callee, g, by);
        }
        case SStm::Kind::probe: return *discover(s, caller, f);
    }
    return A::skip();
}

amb::arch::Architecture ServiceArchitecture::lower() {
    if (lowered_) return arch_;
    discoveries_.clear();
    mappings_.clear();
    resolved_.clear();
    for (const Svc& s : services_)
        for (const Function& f : s.functions) {
            amb::arch::Function af;
            af.name = f.name;
            for (const auto& [n, p] : f.params) {
                if (const nat* x = std::get_if<nat>(&p)) af.params.push_back(*x);
                else
                    for (const auto& [field, reg] : std::get<Record>(p).fields) af.params.push_back(reg);
            }
            af.body = lower(f.body, s, f);
            af.result = f.result;
            af.api = f.api;
            arch_.define(s.name, std::move(af));
        }
    for (const ClientDecl& c : clients_) arch_.client(c.name, c.service, c.function, c.modes, c.repeat);
    lowered_ = true;
    arch_.validate();
    // one directed alignment per calling direction between distinct services
    call_alignments_.clear();
    std::map<std::pair<std::string, std::string>, std::vector<std::string>> edges;
    std::function<void(const std::string&, const std::string&, const amb::arch::Stm&)> walk =
        [&](const std::string& svc_name, const std::string& fn_name, const amb::arch::Stm& st) {
            if (st.kind == amb::arch::Stm::Kind::call && st.component != svc_name)
                edges[{svc_name, st.component}].push_back(svc_name + "." + fn_name + " -> " + st.component + "." + st.function);
            for (const auto& k : st.kids) walk(svc_name, fn_name, k);
        };
    for (const auto& comp : arch_.components())
        for (const auto& fun : comp.functions) walk(comp.name, fun.name, fun.body);
    for (auto& [k, calls] : edges) {
        std::sort(calls.begin(), calls.end());
        calls.erase(std::unique(calls.begin(), calls.end()), calls.end());
        call_alignments_.push_back({k.first, k.second, calls, &alignment(k.first, k.second)});
    }
    return arch_;
}

amb::arch::Compiled ServiceArchitecture::compile(const amb::arch::CompileOptions& opt) { return lower().compile(opt); }

}  // namespace onto::svc
