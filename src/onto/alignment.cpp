// formallogic -- ontology alignment by minimum-cost maximum flow (faithful port).
// GNU GPL v3 or later (see COPYING).
#include "onto/alignment.hpp"

#include <algorithm>
#include <cfloat>
#include <cstdio>
#include <sstream>
#include <stdexcept>

namespace onto {

namespace {

/// Java int arithmetic: wrap to 32 bits.
std::int32_t w(std::int64_t v) { return static_cast<std::int32_t>(static_cast<std::uint32_t>(static_cast<std::uint64_t>(v))); }

std::vector<const Concept*> concepts_of_impl(const Ontology& o, bool java_compat) {
    auto cs = o.concepts();
    if (!java_compat) std::sort(cs.begin(), cs.end(), [](const Concept* a, const Concept* b) { return a->name() < b->name(); });
    return cs;
}

std::string fmt(double v) {
    if (std::isnan(v)) return "NaN";
    if (std::isinf(v)) return v > 0 ? "Infinity" : "-Infinity";
    char b[64];
    std::snprintf(b, sizeof b, "%.9f", v);
    return b;
}

}  // namespace

// =========================================================================== MinCostMaxFlow

bool MinCostMaxFlow::search(int src, int sink) {
    std::fill(found_.begin(), found_.end(), false);
    std::fill(dist_.begin(), dist_.end(), INF);
    dist_[static_cast<std::size_t>(src)] = 0;
    const auto& cap = *cap_;
    const auto& cost = *cost_;
    while (src != n_) {
        int best = n_;
        const auto s = static_cast<std::size_t>(src);
        found_[s] = true;
        for (int k = 0; k < n_; ++k) {
            const auto kk = static_cast<std::size_t>(k);
            if (found_[kk]) continue;
            if (flow_[kk][s] != 0) {
                const std::int32_t val = w(static_cast<std::int64_t>(dist_[s]) + pi_[s] - pi_[kk] - cost[kk][s]);
                if (dist_[kk] > val) { dist_[kk] = val; dad_[kk] = src; }
            }
            if (flow_[s][kk] < cap[s][kk]) {
                const std::int32_t val = w(static_cast<std::int64_t>(dist_[s]) + pi_[s] - pi_[kk] + cost[s][kk]);
                if (dist_[kk] > val) { dist_[kk] = val; dad_[kk] = src; }
            }
            if (dist_[kk] < dist_[static_cast<std::size_t>(best)]) best = k;
        }
        src = best;
    }
    for (int k = 0; k < n_; ++k) {
        const auto kk = static_cast<std::size_t>(k);
        pi_[kk] = std::min(w(static_cast<std::int64_t>(pi_[kk]) + dist_[kk]), INF);
    }
    return found_[static_cast<std::size_t>(sink)];
}

MinCostMaxFlow::Result MinCostMaxFlow::max_flow(const std::vector<std::vector<std::int32_t>>& cap,
                                                const std::vector<std::vector<std::int32_t>>& cost, int src, int sink,
                                                std::int32_t max_flow) {
    cap_ = &cap;
    cost_ = &cost;
    n_ = static_cast<int>(cap.size());
    const auto n = static_cast<std::size_t>(n_);
    found_.assign(n, false);
    flow_.assign(n, std::vector<std::int32_t>(n, 0));
    dist_.assign(n + 1, 0);
    dad_.assign(n, 0);
    pi_.assign(n, 0);
    Result r;
    if (sorted_) r.mined_paths = java::JSet<std::pair<std::int32_t, std::vector<std::int32_t>>>::of({}, true);
    std::int32_t totflow = 0, totcost = 0;
    while (search(src, sink)) {
        std::int32_t local = 0, amt = INF;
        std::vector<std::int32_t> path;
        for (int x = sink; x != src; x = dad_[static_cast<std::size_t>(x)]) {
            const auto xx = static_cast<std::size_t>(x), d = static_cast<std::size_t>(dad_[xx]);
            amt = std::min(amt, flow_[xx][d] != 0 ? flow_[xx][d] : w(static_cast<std::int64_t>(cap[d][xx]) - flow_[d][xx]));
        }
        for (int x = sink; x != src; x = dad_[static_cast<std::size_t>(x)]) {
            const auto xx = static_cast<std::size_t>(x), d = static_cast<std::size_t>(dad_[xx]);
            if (x != sink) path.push_back(x);
            if (flow_[xx][d] != 0) {
                flow_[xx][d] = w(static_cast<std::int64_t>(flow_[xx][d]) - amt);
                local = w(static_cast<std::int64_t>(local) - static_cast<std::int64_t>(w(static_cast<std::int64_t>(amt) * cost[xx][d])));
            } else {
                flow_[d][xx] = w(static_cast<std::int64_t>(flow_[d][xx]) + amt);
                local = w(static_cast<std::int64_t>(local) + static_cast<std::int64_t>(w(static_cast<std::int64_t>(amt) * cost[d][xx])));
            }
        }
        totcost = w(static_cast<std::int64_t>(totcost) + local);
        std::reverse(path.begin(), path.end());
        r.mined_paths.add({local, path});
        totflow = w(static_cast<std::int64_t>(totflow) + amt);
        max_flow = w(static_cast<std::int64_t>(max_flow) - amt);
        if (max_flow <= 0) break;
    }
    r.total_flow = totflow;
    r.total_cost = totcost;
    return r;
}

// =========================================================================== results

std::string ConceptPath::to_string() const {
    if (concept_name.empty() && field.empty()) return ontology;
    if (field.empty()) return ontology + "." + concept_name;
    return ontology + "." + concept_name + "." + field;
}

void Alignment::add(const AlignmentToken& concept_token, const AlignmentToken& field) {
    for (auto& [c, fs] : items_)
        if (c.src == concept_token.src && c.dst == concept_token.dst && java::compare(c.score, concept_token.score) == 0) {
            fs.push_back(field);
            return;
        }
    items_.push_back({concept_token, {field}});
}

std::vector<AlignmentToken> Alignment::concepts() const {
    std::vector<AlignmentToken> out;
    for (const auto& [c, fs] : items_) out.push_back(c);
    std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) {
        return std::tie(a.src, a.dst) < std::tie(b.src, b.dst);
    });
    return out;
}

std::vector<AlignmentToken> Alignment::fields(const AlignmentToken& concept_token) const {
    for (const auto& [c, fs] : items_)
        if (c.src == concept_token.src && c.dst == concept_token.dst && java::compare(c.score, concept_token.score) == 0) {
            auto out = fs;
            std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return std::tie(a.src, a.dst) < std::tie(b.src, b.dst); });
            return out;
        }
    return {};
}

std::optional<AlignmentToken> Alignment::of(const std::string& src_concept) const {
    for (const auto& [c, fs] : items_)
        if (c.src.concept_name == src_concept) return c;
    return std::nullopt;
}

std::vector<std::string> Alignment::lines() const {
    std::vector<std::string> out;
    for (const auto& [c, fs] : items_) {
        out.push_back("CONCEPT " + c.src.to_string() + " -> " + c.dst.to_string() + " " + fmt(c.score));
        for (const auto& f : fs) out.push_back("FIELD " + f.src.to_string() + " -> " + f.dst.to_string() + " " + fmt(f.score));
    }
    std::sort(out.begin(), out.end());
    return out;
}

std::string Alignment::to_string() const {
    std::string out;
    for (const auto& c : concepts()) {
        out += "Alignment: " + c.src.to_string() + " --> " + c.dst.to_string() + "\n* Cost: " + fmt(c.score) +
               "\n* Field Correspondence: \n";
        for (const auto& f : fields(c))
            out += f.src.to_string() + "-->" + f.dst.to_string() + " with cost: " + fmt(f.score) + "\n";
        out += "\n";
    }
    return out;
}

// =========================================================================== Correspondence

namespace {

java::JSet<std::string> unmatched_left(const Correspondence& c) {
    auto s = java::JSet<std::string>::of(c.left->mapping().keys(), !c.java_compat);
    for (const auto& k : c.map.keys()) s.remove(k);
    return s;
}

java::JSet<std::string> unmatched_right(const Correspondence& c) {
    auto s = java::JSet<std::string>::of(c.right->mapping().keys(), !c.java_compat);
    for (const auto& inner : c.map.values())
        for (const auto& k : inner->keys()) s.remove(k);
    return s;
}

bool left_is_concept(const Correspondence& c, const std::string& field) {
    const Member* m = c.left->mapping().get(field);
    return m && m->is_concept();
}

/// The alignment is directed, left to right: a right field is classified (a
/// concept or not) as the left concept's field of the same name is.
bool right_is_concept(const Correspondence& c, const std::string& field) { return left_is_concept(c, field); }

template <class K, class V>
java::JMap<K, V> new_map(bool java_compat) {
    return java_compat ? java::JMap<K, V>() : java::JMap<K, V>::sorted_by_key();
}

}  // namespace

void Correspondence::put(const std::string& src, const std::string& dst, double cost, double correction) {
    if (!map.contains(src)) map.put(src, std::make_shared<java::JMap<std::string, double>>(new_map<std::string, double>(java_compat)));
    map.at(src)->put(dst, cost / correction);
}

double Correspondence::map_cost() const {
    std::vector<double> v;
    for (const auto& inner : map.values())
        for (double x : inner->values()) v.push_back(x);
    return java::total(v, java_compat);
}

std::shared_ptr<Correspondence> Correspondence::update_over_fields(const Coster& c) const {
    const double name_distance = c.weight(left->name(), right->name());
    const auto all_left = unmatched_left(*this), all_right = unmatched_right(*this);
    auto upd = std::make_shared<Correspondence>(Correspondence{left, right, java_compat, 0, new_map<std::string, std::shared_ptr<java::JMap<std::string, double>>>(java_compat)});
    upd->map = java::JMap<std::string, std::shared_ptr<java::JMap<std::string, double>>>::copy_of(map);
    if (!all_left.empty() && !all_right.empty()) {
        std::vector<std::string> left_any, right_any;
        for (const auto& x : all_left.items())
            if (!left_is_concept(*this, x)) left_any.push_back(x);
        for (const auto& y : all_right.items())
            if (!right_is_concept(*this, y)) right_any.push_back(y);
        for (const auto& x : left_any) {
            const NativeType xt = left->mapping().at(x).get_type();
            std::optional<std::pair<double, std::string>> best;
            for (const auto& o1 : right_any) {
                const NativeType ot = right->mapping().at(o1).get_type();
                const double cost = c.weight(x, xt, o1, ot);
                if (!best || java::compare(cost, best->first) < 0) best = {cost, o1};
            }
            if (best) upd->put(x, best->second, best->first, 1.0);
        }
    }
    upd->overall_cost = upd->map_cost() + name_distance;
    return upd;
}

void Correspondence::self_update_with_concept_alignment(
    const java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>& corr2) {
    const auto all_left = unmatched_left(*this), all_right = unmatched_right(*this);
    if (all_left.empty() || all_right.empty()) return;
    std::vector<std::string> left_c, right_c;
    for (const auto& x : all_left.items())
        if (left_is_concept(*this, x)) left_c.push_back(x);
    for (const auto& y : all_right.items())
        if (right_is_concept(*this, y)) right_c.push_back(y);
    for (const auto& x : left_c) {
        const std::string var_x = left->mapping().at(x).target->name();
        double min_val = DBL_MAX;
        std::optional<std::string> cand;
        for (const auto& y : right_c) {
            const Member* rm = right->mapping().get(y);
            if (!rm) throw std::runtime_error("ontology alignment: NullPointerException on field " + y + " of " + right->name());
            if (!rm->target) {
                // a concept on the left, not on the right: the original fails (ClassCastException); corrected: no match
                if (!java_compat) continue;
                throw std::runtime_error("ontology alignment: ClassCastException: field " + y + " of " + right->name() +
                                         " is not a concept");
            }
            const auto* z = corr2.get({var_x, rm->target->name()});
            if (z && (*z)->overall_cost < min_val) {
                min_val = (*z)->overall_cost;
                cand = y;
            }
        }
        if (cand) put(x, *cand, min_val, 1.0);
    }
}

void Correspondence::finalize_cost(const Coster& c) {
    const double name_distance = c.weight(left->name(), right->name());
    std::vector<double> counts, values;
    for (const auto& inner : map.values()) counts.push_back(static_cast<double>(inner->size()));
    for (const auto& inner : map.values())
        for (double v : inner->values()) values.push_back(v);
    const auto all_left = unmatched_left(*this), all_right = unmatched_right(*this);
    overall_cost = name_distance + (java::total(values, java_compat) / java::total(counts, java_compat)) +
                   static_cast<double>(all_left.size() + all_right.size());
}

void Correspondence::recompute_field_cost(const Coster& c) {
    auto all_left = java::JSet<std::string>::of(left->mapping().keys(), !java_compat);
    auto all_right = java::JSet<std::string>::of(right->mapping().keys(), !java_compat);
    all_left.retain_all([&](const std::string& k) { return map.contains(k); });
    std::set<std::string> targets;
    for (const auto& inner : map.values())
        for (const auto& k : inner->keys()) targets.insert(k);
    all_right.retain_all([&](const std::string& k) { return targets.contains(k); });
    for (const auto& x : all_left.items()) {
        auto* val = map.get(x);
        if (!val) continue;
        for (const auto& y : all_right.items())
            if ((*val)->contains(y))
                (*val)->put(y, c.weight(x, left->mapping().at(x).get_type(), y, right->mapping().at(y).get_type()));
    }
}

// =========================================================================== LabelledMatrix

LabelledMatrix::LabelledMatrix(std::vector<std::string> rows, std::vector<std::string> cols)
    : rows_(std::move(rows)), cols_(std::move(cols)), m_(static_cast<Eigen::Index>(rows_.size()), static_cast<Eigen::Index>(cols_.size())) {
    for (std::size_t i = 0; i < rows_.size(); ++i) r_[rows_[i]] = static_cast<int>(i);
    for (std::size_t i = 0; i < cols_.size(); ++i) c_[cols_[i]] = static_cast<int>(i);
}

bool LabelledMatrix::put(const std::string& row, const std::string& col, double v) {
    auto i = r_.find(row);
    auto j = c_.find(col);
    if (i == r_.end() || j == c_.end()) return false;
    m_.coeffRef(i->second, j->second) = v;
    return true;
}

double LabelledMatrix::get(const std::string& row, const std::string& col) const {
    auto i = r_.find(row);
    auto j = c_.find(col);
    if (i == r_.end() || j == c_.end()) return 0;
    return m_.coeff(i->second, j->second);
}

std::optional<LabelledMatrix> LabelledMatrix::mult(const LabelledMatrix& rhs) const {
    if (cols_ != rhs.rows_) return std::nullopt;
    LabelledMatrix r(rows_, rhs.cols_);
    r.m_ = (m_ * rhs.m_).pruned();
    return r;
}

LabelledMatrix LabelledMatrix::transpose() const {
    LabelledMatrix r(cols_, rows_);
    r.m_ = m_.transpose();
    return r;
}

std::set<std::string> LabelledMatrix::Builder::rows() const {
    std::set<std::string> out;
    for (const auto& [r, cs] : m_) out.insert(r);
    return out;
}

std::set<std::string> LabelledMatrix::Builder::cols() const {
    std::set<std::string> out;
    for (const auto& [r, cs] : m_)
        for (const auto& [c, v] : cs) out.insert(c);
    return out;
}

std::optional<LabelledMatrix> LabelledMatrix::Builder::generate(const std::vector<std::string>& rows,
                                                                const std::vector<std::string>& cols) const {
    const std::set<std::string> rs(rows.begin(), rows.end()), cs(cols.begin(), cols.end());
    for (const auto& r : this->rows())
        if (!rs.contains(r)) return std::nullopt;
    for (const auto& c : this->cols())
        if (!cs.contains(c)) return std::nullopt;
    LabelledMatrix out(rows, cols);
    for (const auto& [r, cm] : m_)
        for (const auto& [c, v] : cm) out.put(r, c, v);
    return out;
}

// =========================================================================== OntologyAlignment

OntologyAlignment::OntologyAlignment(const Ontology& src, const Ontology& dst, Embedding& embedding, AlignmentOptions opt)
    : src_(src), dst_(dst), opt_(opt), coster_(embedding, opt.java_compat) {
    simple_ = new_map<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>(opt.java_compat);
    over_cost_ = new_map<std::pair<std::string, std::string>, double>(opt.java_compat);
    if (!src.check_if_ok())
        throw std::invalid_argument("Error: the Ontology is not well-defined (as it contains cycles): " + src.name());
    if (!dst.check_if_ok())
        throw std::invalid_argument("Error: the Ontology is not well-defined (as it contains cycles): " + dst.name());
}

bool OntologyAlignment::add_edge(int u, int v, Edge e) {
    if (u == v) throw std::runtime_error("ontology alignment: loops not allowed");
    for (const auto& [a, b, x] : edges_)
        if (x == e) return false;  // the same edge object (equals) is already there
    if (!endpoints_.insert({u, v}).second) return false;
    edges_.emplace_back(u, v, e);
    return true;
}

int OntologyAlignment::surf(const Concept& c, int side, int max_opposite) {
    auto& vis = visited_[side];
    const std::string& name = c.name();
    if (auto it = vis.find(name); it != vis.end()) return it->second;
    const int val = ai_++;
    vis[name] = val;
    visited_inv_[side][val] = name;
    auto entries = c.mapping().entries();
    if (!opt_.java_compat)
        std::sort(entries.begin(), entries.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    for (const auto& [field, m] : entries) {
        const int id = m.target ? surf(*m.target, side, max_opposite) : ai_++;
        if (id != val) {
            field_[side][{name, field}] = id;
            field_inv_[side][id] = {name, field};
            if (side == 1) add_edge(id, val, {id, val, max_opposite, 0});
            else add_edge(val, id, {val, id, max_opposite, 0});
        }
    }
    const int bogus = ai_++;
    bogus_[val] = bogus;
    if (side == 1) add_edge(bogus, val, {bogus, ids_[1], global_n_, 1000});  // sic: the edge object says → sink
    else add_edge(val, bogus, {ids_[0], bogus, global_n_, 1000});            // sic: the edge object says source →
    return val;
}

int OntologyAlignment::surf(const Ontology& o, int side, int max_opposite) {
    names_[side] = o.name();
    ids_[side] = ai_++;
    for (const Concept* c : concepts_of(o)) {
        const int d = surf(*c, side, max_opposite);
        if (side == 1) add_edge(d, ids_[1], {d, ids_[1], max_opposite, 0});
        else add_edge(ids_[0], d, {ids_[0], d, max_opposite, 0});
    }
    const int bogus = ai_++;
    bogus_[ids_[side]] = bogus;
    if (side == 1) add_edge(bogus, ids_[1], {bogus, ids_[1], global_n_, 1000});
    else add_edge(ids_[0], bogus, {ids_[0], bogus, global_n_, 1000});
    return ids_[side];
}

bool OntologyAlignment::establish_fields(const Member& s, const Member& d) {
    const auto is = field_[0].find({s.ancestor->name(), s.name});
    const auto id = field_[1].find({d.ancestor->name(), d.name});
    if (is == field_[0].end() || id == field_[1].end()) throw std::runtime_error("ontology alignment: NullPointerException (field id)");
    if (!endpoints_.contains({is->second, id->second}))
        add_edge(is->second, id->second, {is->second, id->second, 1, coster_.int100(s.name, s.type, d.name, d.type)});
    else
        return false;
    return true;
}

namespace {

std::string ic_key(const Member* m, const Concept* c, bool java_compat) {
    // the original identifies a native field by (name, type) only; corrected: (concept, name, type)
    if (m) return std::string("P\x1f") + (java_compat ? "" : m->ancestor->name()) + "\x1f" + m->name + "\x1f" + to_string(m->type);
    return c->equality_key();
}

/// The IConcepts of a concept's fields: a native field, or the referenced concept.
std::vector<std::pair<const Member*, const Concept*>> components(const Concept& c, bool java_compat) {
    std::vector<std::pair<const Member*, const Concept*>> out;
    auto keys = c.mapping().keys();
    if (!java_compat) std::sort(keys.begin(), keys.end());
    for (const auto& k : keys) {
        const Member* m = c.mapping().get(k);
        if (m->target) out.emplace_back(nullptr, m->target);
        else out.emplace_back(m, nullptr);
    }
    return out;
}

bool ic_equals(const Member* m1, const Concept* c1, const Member* m2, const Concept* c2) {
    if (c1 && c2) return c1->equality_key() == c2->equality_key();
    if (m1 && m2) return m1->name == m2->name && m1->type == m2->type;
    return false;  // a native field never equals a concept (its type is never CONCEPT)
}

}  // namespace

bool OntologyAlignment::establish(const Member* sm, const Concept* sc, const Member* dm, const Concept* dc) {
    const bool jc = opt_.java_compat;
    if (!pairs_seen_.insert(ic_key(sm, sc, jc) + "\x1d" + ic_key(dm, dc, jc)).second) return false;
    if (sm) {
        if (dm) return establish_fields(*sm, *dm);
        bool at_least_one = false;
        for (const auto& [ym, yc] : components(*dc, jc)) {
            if (ic_equals(ym, yc, nullptr, dc)) at_least_one = true;
            else if (establish(sm, nullptr, ym, yc)) at_least_one = true;
        }
        return at_least_one;
    }
    if (dc) {
        bool at_least_one = false;
        for (const auto& [xm, xc] : components(*sc, jc)) {
            if (ic_equals(xm, xc, nullptr, sc)) {
                at_least_one = true;
            } else {
                for (const auto& [ym, yc] : components(*dc, jc)) {
                    if (ic_equals(ym, yc, nullptr, dc)) at_least_one = true;
                    else if (establish(xm, xc, ym, yc)) at_least_one = true;
                }
            }
        }
        if (at_least_one) {
            const int bs = bogus_.at(visited_[0].at(sc->name()));
            const int bd = bogus_.at(visited_[1].at(dc->name()));
            add_edge(bs, bd, {bs, bd, global_n_, 2000});
            return true;
        }
        return false;
    }
    bool at_least_one = false;
    for (const auto& [ym, yc] : components(*sc, jc)) {
        if (ic_equals(ym, yc, nullptr, sc)) at_least_one = true;
        else if (establish(ym, yc, dm, nullptr)) at_least_one = true;
    }
    return at_least_one;
}

void OntologyAlignment::flooding() {
    if (flooded_) return;
    global_n_ = src_.count_concept_nodes() + dst_.count_concept_nodes();
    surf(src_, 0, dst_.count_concept_nodes());
    surf(dst_, 1, src_.count_concept_nodes());
    for (const Concept* l : concepts_of(src_))
        for (const Concept* r : concepts_of(dst_)) establish(nullptr, l, nullptr, r);
    const int b0 = bogus_.at(ids_[0]), b1 = bogus_.at(ids_[1]);
    add_edge(b0, b1, {b0, b1, global_n_, 2000});
    const auto n = static_cast<std::size_t>(ai_);
    std::vector<std::vector<std::int32_t>> cap(n, std::vector<std::int32_t>(n, 0)), cost(n, std::vector<std::int32_t>(n, 0));
    for (const auto& [u, v, e] : edges_) {
        cap[static_cast<std::size_t>(e.src)][static_cast<std::size_t>(e.dst)] = e.capacity;
        cost[static_cast<std::size_t>(e.src)][static_cast<std::size_t>(e.dst)] = java::to_int(e.cost * 100.0);
    }
    MinCostMaxFlow algo(!opt_.java_compat);
    auto result = algo.max_flow(cap, cost, ids_[0], ids_[1], dst_.count_concept_nodes());
    for (const auto& [local, path] : result.mined_paths.items()) {
        if (path.size() != 4) continue;
        auto sc = visited_inv_[0].find(path[0]);
        auto dc = visited_inv_[1].find(path[3]);
        if (sc == visited_inv_[0].end() || dc == visited_inv_[1].end())
            throw std::runtime_error("ontology alignment: NullPointerException (a path of 4 nodes not between concepts)");
        const std::pair<std::string, std::string> ipk{sc->second, dc->second};
        if (!simple_.contains(ipk))
            simple_.put(ipk, std::make_shared<Correspondence>(Correspondence{
                                 src_.find(sc->second), dst_.find(dc->second), opt_.java_compat, 0,
                                 new_map<std::string, std::shared_ptr<java::JMap<std::string, double>>>(opt_.java_compat)}));
        if (const double* prev = over_cost_.get(ipk)) over_cost_.put(ipk, *prev + local);
        else over_cost_.put(ipk, local * 1.0);
        auto sf = field_inv_[0].find(path[1]);
        auto df = field_inv_[1].find(path[2]);
        if (sf != field_inv_[0].end() && df != field_inv_[1].end()) simple_.at(ipk)->put(sf->second.second, df->second.second, local, 100);
    }
    for (const auto& [k, c] : simple_.entries()) {
        const double total = over_cost_.at(k);
        for (const auto& [f, inner] : c->map.entries())
            for (const auto& [g, v] : inner->entries()) {
                field_matrix_.put(f, g, 1.0 - v / total);
                field_matrix_.put(g, f, 1.0 - v / total);
            }
    }
    const double actual = java::total(over_cost_.values(), opt_.java_compat);
    over_cost_.replace_all([&](const auto& k, double v) {
        simple_.at(k)->overall_cost = v / actual;
        return simple_.at(k)->overall_cost;
    });
    flooded_ = true;
}

java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>> OntologyAlignment::fieldwise(bool refine,
                                                                                                             bool before) {
    flooding();
    using Inner = java::JMap<std::string, std::shared_ptr<Correspondence>>;
    const bool jc = opt_.java_compat;
    auto corr = new_map<std::string, std::shared_ptr<Inner>>(jc);
    for (const auto& [k, c] : simple_.entries()) {
        if (!corr.contains(k.first)) corr.put(k.first, std::make_shared<Inner>(new_map<std::string, std::shared_ptr<Correspondence>>(jc)));
        corr.at(k.first)->put(k.second, c);
    }
    for (const auto& [k, inner] : corr.entries())
        for (const auto& [k2, c] : inner->entries()) c->recompute_field_cost(coster_);
    if (refine)
        for (const auto& [k, inner] : corr.entries())
            inner->replace_all([&](const std::string&, const std::shared_ptr<Correspondence>& c) { return c->update_over_fields(coster_); });
    auto result = new_map<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>(jc);
    if (before) {
        auto all = new_map<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>(jc);
        for (const auto& [k, inner] : corr.entries())
            for (const auto& [k2, c] : inner->entries()) all.put({k, k2}, c);
        for (const auto& [k, inner] : corr.entries())
            for (const auto& [k2, c] : inner->entries()) c->self_update_with_concept_alignment(all);
    }
    for (const auto& [k, inner] : corr.entries()) {
        std::optional<std::pair<std::string, std::shared_ptr<Correspondence>>> best;
        for (const auto& [k2, c] : inner->entries())
            if (!best || java::compare(c->overall_cost, best->second->overall_cost) < 0) best = {k2, c};
        if (best) result.put({k, best->first}, best->second);
    }
    if (!before)
        for (const auto& c : result.values()) c->self_update_with_concept_alignment(result);
    for (const auto& c : result.values()) c->finalize_cost(coster_);
    return result;
}

Alignment OntologyAlignment::run(bool field_refine, bool concept_cost_before_assignment) {
    // each run starts afresh (the original keeps the refined correspondences of a previous run)
    flooded_ = false;
    ai_ = global_n_ = 0;
    for (int j = 0; j < 2; ++j) {
        names_[j].clear();
        ids_[j] = 0;
        visited_[j].clear();
        visited_inv_[j].clear();
        field_[j].clear();
        field_inv_[j].clear();
    }
    bogus_.clear();
    edges_.clear();
    endpoints_.clear();
    pairs_seen_.clear();
    simple_ = new_map<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>(opt_.java_compat);
    over_cost_ = new_map<std::pair<std::string, std::string>, double>(opt_.java_compat);
    field_matrix_ = {};
    const auto result = fieldwise(field_refine, concept_cost_before_assignment);
    Alignment a(src_.name(), dst_.name());
    for (const auto& [k, c] : result.entries()) {
        const AlignmentToken ct{{src_.name(), k.first, {}}, {dst_.name(), k.second, {}}, c->overall_cost};
        for (const auto& [f, inner] : c->map.entries())
            for (const auto& [g, v] : inner->entries())
                a.add(ct, {{src_.name(), k.first, f}, {dst_.name(), k.second, g}, v});
    }
    return a;
}

const java::JMap<std::pair<std::string, std::string>, std::shared_ptr<Correspondence>>& OntologyAlignment::flow_correspondences() {
    flooding();
    return simple_;
}

const LabelledMatrix::Builder& OntologyAlignment::field_matrix() {
    flooding();
    return field_matrix_;
}

std::vector<const Concept*> OntologyAlignment::concepts_of(const Ontology& o) const {
    return concepts_of_impl(o, opt_.java_compat);
}

std::string OntologyAlignment::from_idx(int x) const {
    auto clean = [](std::string s) {
        std::replace(s.begin(), s.end(), ' ', '_');
        return s;
    };
    for (int j = 0; j < 2; ++j) {
        if (auto it = visited_inv_[j].find(x); it != visited_inv_[j].end()) return clean(names_[j] + "_" + it->second);
        if (auto it = field_inv_[j].find(x); it != field_inv_[j].end())
            return clean(names_[j] + "_" + it->second.first + "_" + it->second.second);
    }
    return "none" + std::to_string(x);
}

std::string OntologyAlignment::dot() {
    flooding();
    std::ostringstream os;
    os << "strict digraph G {\n";
    for (int v = 0; v < ai_; ++v) os << "  " << from_idx(v) << ";\n";
    for (const auto& [u, v, e] : edges_)
        os << "  " << from_idx(u) << " -> " << from_idx(v) << " [ label=\"cost=" << e.cost << " cap=" << e.capacity << "\" ];\n";
    os << "}\n";
    return os.str();
}

}  // namespace onto
