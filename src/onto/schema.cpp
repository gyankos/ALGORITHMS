// formallogic -- simple ontologies: native types, concepts, barbara parser, OWL import.
// GNU GPL v3 or later (see COPYING).
#include "onto/schema.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <fstream>
#include <functional>
#include <sstream>
#include <stdexcept>

#ifdef FORMALLOGIC_HAVE_SERD
#include <serd/serd.h>
#endif

namespace onto {

// =========================================================================== native types

namespace {

constexpr NativeType all_types[] = {
    NativeType::STRING, NativeType::LIST_STRING, NativeType::DOUBLE, NativeType::LIST_DOUBLE,
    NativeType::INTEGER, NativeType::LIST_INTEGER, NativeType::BOOLEAN, NativeType::LIST_BOOLEAN,
    NativeType::DATE, NativeType::LIST_DATE, NativeType::DAY, NativeType::LIST_DAY,
    NativeType::MONTH, NativeType::LIST_MONTH, NativeType::WEEK, NativeType::LIST_WEEK,
    NativeType::YEAR, NativeType::LIST_YEAR, NativeType::CONCEPT, NativeType::LIST_CONCEPT};
constexpr std::size_t ntypes = sizeof(all_types) / sizeof(all_types[0]);

std::size_t ix(NativeType t) { return static_cast<std::size_t>(t); }

}  // namespace

const char* to_string(NativeType t) {
    static const char* names[] = {"STRING", "LIST_STRING", "DOUBLE", "LIST_DOUBLE", "INTEGER", "LIST_INTEGER",
                                  "BOOLEAN", "LIST_BOOLEAN", "DATE", "LIST_DATE", "DAY", "LIST_DAY",
                                  "MONTH", "LIST_MONTH", "WEEK", "LIST_WEEK", "YEAR", "LIST_YEAR",
                                  "CONCEPT", "LIST_CONCEPT"};
    return names[ix(t)];
}

std::optional<NativeType> native_type(const std::string& name) {
    for (NativeType t : all_types)
        if (name == to_string(t)) return t;
    return std::nullopt;
}

NativeType as_list(NativeType t) {
    switch (t) {
        case NativeType::STRING: return NativeType::LIST_STRING;
        case NativeType::DOUBLE: return NativeType::LIST_DOUBLE;
        case NativeType::INTEGER: return NativeType::LIST_INTEGER;
        case NativeType::BOOLEAN: return NativeType::LIST_BOOLEAN;
        case NativeType::DATE: return NativeType::LIST_DATE;
        case NativeType::DAY: return NativeType::LIST_DAY;
        case NativeType::MONTH: return NativeType::LIST_MONTH;
        case NativeType::WEEK: return NativeType::WEEK;  // sic, as in the original
        case NativeType::YEAR: return NativeType::LIST_YEAR;
        case NativeType::CONCEPT: return NativeType::LIST_CONCEPT;
        default: return t;
    }
}

namespace {

bool is_list_type(NativeType t) {
    switch (t) {
        case NativeType::LIST_STRING: case NativeType::LIST_DOUBLE: case NativeType::LIST_INTEGER:
        case NativeType::LIST_BOOLEAN: case NativeType::LIST_DATE: case NativeType::LIST_DAY:
        case NativeType::LIST_MONTH: case NativeType::LIST_WEEK: case NativeType::LIST_YEAR:
        case NativeType::LIST_CONCEPT: return true;
        default: return false;
    }
}

std::vector<std::vector<bool>> conversions(bool java_compat) {
        std::vector<std::vector<bool>> g(ntypes, std::vector<bool>(ntypes, false));
        auto edge = [&](NativeType a, NativeType b) { if (a != b) g[ix(a)][ix(b)] = true; };
        for (NativeType x : all_types) {
            if (x != as_list(x)) edge(x, as_list(x));
            if (x != NativeType::CONCEPT && x != NativeType::LIST_CONCEPT && x != NativeType::STRING &&
                (java_compat || !is_list_type(x)))
                edge(x, NativeType::STRING);
        }
        edge(NativeType::DAY, NativeType::DOUBLE);
        edge(NativeType::DAY, NativeType::DATE);
        edge(NativeType::MONTH, NativeType::DATE);
        edge(NativeType::MONTH, NativeType::DOUBLE);
        edge(NativeType::WEEK, NativeType::DATE);
        edge(NativeType::WEEK, NativeType::DOUBLE);
        edge(NativeType::YEAR, NativeType::DATE);
        edge(NativeType::YEAR, NativeType::DOUBLE);
        edge(NativeType::BOOLEAN, NativeType::DOUBLE);
        edge(NativeType::BOOLEAN, NativeType::INTEGER);
        edge(NativeType::INTEGER, NativeType::DOUBLE);
        if (!java_compat)  // lists convert element-wise
            for (NativeType a : all_types)
                for (NativeType b : all_types)
                    if (!is_list_type(a) && !is_list_type(b) && g[ix(a)][ix(b)] && as_list(a) != a && as_list(b) != b &&
                        b != NativeType::CONCEPT)
                        edge(as_list(a), as_list(b));
        for (std::size_t k = 0; k < ntypes; ++k)  // Warshall; no self loops (simple graph)
            for (std::size_t i = 0; i < ntypes; ++i)
                if (g[i][k])
                    for (std::size_t j = 0; j < ntypes; ++j)
                        if (g[k][j] && i != j) g[i][j] = true;
        return g;
}

}  // namespace

double is_subset_of(NativeType src, NativeType dst, bool java_compat) {
    if (src == dst) return 1.0;
    static const std::vector<std::vector<bool>> original = conversions(true), corrected = conversions(false);
    return (java_compat ? original : corrected)[ix(src)][ix(dst)] ? 1.1 : 2.0;
}

// =========================================================================== concepts

const std::string& Member::semantic_name() const { return target ? target->name() : name; }

void Concept::collect_concepts(std::set<std::string>& out) const {
    if (!out.insert(name_).second) return;
    for (const Member& m : mapping_.values())
        if (m.target) m.target->collect_concepts(out);
}

int Concept::count_concept_nodes(std::set<std::string>& visited) const {
    if (!visited.insert(name_).second) return 0;
    int count = 0;
    for (const Member& m : mapping_.values()) count += m.target ? m.target->count_concept_nodes(visited) : 1;
    return count;
}

std::string Concept::equality_key() const {
    std::set<std::string> cc;
    collect_concepts(cc);
    std::string k = "C\x1f" + name_ + "\x1f";
    for (const auto& c : cc) k += c + "\x1e";
    k += "\x1f";
    for (const auto& l : list_) k += l + "\x1e";
    return k;
}

// =========================================================================== ontologies

Ontology::Ontology(const Ontology& o) { *this = o; }

Ontology& Ontology::operator=(const Ontology& o) {
    if (this != &o) *this = assemble(o.name_, o.decls_);
    return *this;
}

Ontology Ontology::assemble(std::string name, const std::vector<ConceptDecl>& decls) {
    Ontology onto;
    onto.name_ = std::move(name);
    // ontologyConcepts: a HashMap<String, Concept>; a concept declared twice keeps the first
    java::JMap<std::string, std::size_t> by_name;
    std::vector<std::unique_ptr<Concept>> made;
    for (const ConceptDecl& d : decls) {
        if (by_name.contains(d.name)) continue;
        auto c = std::make_unique<Concept>(d.name);
        for (const FieldDecl& f : d.fields) {
            Member m;
            m.ancestor = c.get();
            if (f.type) {
                m.name = f.name;
                m.type = f.list ? as_list(*f.type) : *f.type;
            } else {
                m.name = f.target;  // a placeholder: ConceptProperty(c, conceptName, CONCEPT)
                m.type = f.list ? NativeType::LIST_CONCEPT : NativeType::CONCEPT;
            }
            if (f.list) c->list_.insert(f.name);
            c->mapping_.put(f.name, m);
        }
        by_name.put(d.name, made.size());
        made.push_back(std::move(c));
        onto.decls_.push_back(d);
    }
    // resolve the references (the placeholders keep their place in the map)
    for (auto& c : made) {
        std::vector<std::pair<std::string, std::string>> refs;
        for (const auto& [k, m] : c->mapping_.entries())
            if (!m.target && (m.type == NativeType::CONCEPT || m.type == NativeType::LIST_CONCEPT)) refs.emplace_back(k, m.name);
        for (const auto& [k, target] : refs) {
            const std::size_t* at = by_name.get(target);
            if (!at)
                throw std::invalid_argument("ERROR:  ontology '" + onto.name_ +
                                            "' has a field referring to an undeclared concept, " + target);
            Member m = c->mapping_.at(k);
            m.target = made[*at].get();
            c->mapping_.put(k, m);
        }
    }
    for (const auto& [n, i] : by_name.entries()) onto.concepts_.push_back(std::move(made[i]));
    return onto;
}

std::vector<const Concept*> Ontology::concepts() const {
    std::vector<const Concept*> out;
    for (const auto& c : concepts_) out.push_back(c.get());
    return out;
}

const Concept* Ontology::find(const std::string& target) const {
    for (const auto& c : concepts_)
        if (c->name() == target) return c.get();
    return nullptr;
}

int Ontology::count_concept_nodes() const {
    int count = 0;
    std::set<std::string> visited;
    for (const auto& c : concepts_) count += c->count_concept_nodes(visited);
    return count;
}

bool Ontology::check_if_ok() const {
    std::map<std::string, std::set<std::string>> g;
    for (const auto& c : concepts_)
        for (const Member& m : c->mapping().values())
            if (m.target && m.target->name() != c->name()) g[c->name()].insert(m.target->name());
    std::map<std::string, int> state;
    std::function<bool(const std::string&)> cyclic = [&](const std::string& v) {
        state[v] = 1;
        for (const auto& w : g[v]) {
            if (state[w] == 1) return true;
            if (state[w] == 0 && cyclic(w)) return true;
        }
        state[v] = 2;
        return false;
    };
    for (const auto& c : concepts_)
        if (state[c->name()] == 0 && cyclic(c->name())) return false;
    return true;
}

std::vector<ConceptDecl> Ontology::declarations() const { return decls_; }

std::string Ontology::to_barbara() const {
    auto q = [](const std::string& s) { return "\"" + s + "\""; };
    std::string out = q(name_) + " {\n";
    for (const ConceptDecl& d : decls_) {
        out += "  concept " + q(d.name) + " {\n";
        for (const FieldDecl& f : d.fields) {
            out += "    " + q(f.name) + ": " + (f.list ? "LIST " : "");
            out += f.type ? std::string(to_string(*f.type)) : "CONCEPT " + q(f.target);
            out += "\n";
        }
        out += "  }\n";
    }
    return out + "}\n";
}

// =========================================================================== barbara

namespace {

/// The lexer and parser of barbara.g4:
///   ontology : EscapedString '{' concept* '}' ;
///   concept  : 'concept' EscapedString '{' properties* '}' ;
///   properties : EscapedString ':' LIST? native_type ;
///   native_type : STRING | DOUBLE | INTEGER | BOOLEAN | DATE | YEAR | MONTH | DAY | WEEK
///               | 'CONCEPT' EscapedString ;
/// with // and /* */ comments.  Ontology.unescape strips the surrounding quotes
/// (all leading and trailing ' and " characters), and nothing else.
class Barbara {
public:
    explicit Barbara(const std::string& s) : s_(s) {}

    Ontology parse() {
        const std::string name = unescape(expect_string());
        expect("{");
        std::vector<ConceptDecl> decls;
        while (peek_word() == "concept") decls.push_back(target());
        expect("}");
        skip();
        if (i_ < s_.size()) fail("extraneous input");
        return Ontology::assemble(name, decls);
    }

private:
    ConceptDecl target() {
        expect_word("concept");
        ConceptDecl d{unescape(expect_string()), {}};
        expect("{");
        for (skip(); i_ < s_.size() && s_[i_] == '"'; skip()) {
            FieldDecl f;
            f.name = unescape(expect_string());
            expect(":");
            std::string w = word();
            if (w == "LIST") {
                f.list = true;
                w = word();
            }
            if (w == "CONCEPT") {
                f.target = unescape(expect_string());
            } else {
                static const std::set<std::string> natives = {"STRING", "DOUBLE", "INTEGER", "BOOLEAN", "DATE",
                                                              "YEAR", "MONTH", "DAY", "WEEK"};
                if (!natives.contains(w)) fail("expected a native type, found '" + w + "'");
                f.type = native_type(w);
            }
            d.fields.push_back(std::move(f));
        }
        expect("}");
        return d;
    }

    static std::string unescape(const std::string& x) {
        std::size_t b = 0, e = x.size();
        while (b < e && (x[b] == '\'' || x[b] == '"')) ++b;
        while (e > b && (x[e - 1] == '\'' || x[e - 1] == '"')) --e;
        return x.substr(b, e - b);
    }

    void skip() {
        for (;;) {
            while (i_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[i_]))) ++i_;
            if (s_.compare(i_, 2, "//") == 0) {
                while (i_ < s_.size() && s_[i_] != '\n' && s_[i_] != '\r') ++i_;
            } else if (s_.compare(i_, 2, "/*") == 0) {
                const auto e = s_.find("*/", i_ + 2);
                if (e == std::string::npos) fail("unterminated comment");
                i_ = e + 2;
            } else {
                return;
            }
        }
    }
    std::string peek_word() {
        skip();
        std::size_t j = i_;
        while (j < s_.size() && std::isalpha(static_cast<unsigned char>(s_[j]))) ++j;
        return s_.substr(i_, j - i_);
    }
    std::string word() {
        std::string w = peek_word();
        if (w.empty()) fail("expected a keyword");
        i_ += w.size();
        return w;
    }
    void expect_word(const std::string& w) {
        if (word() != w) fail("expected '" + w + "'");
    }
    void expect(const char* tok) {
        skip();
        if (s_.compare(i_, std::char_traits<char>::length(tok), tok) != 0) fail(std::string("expected '") + tok + "'");
        i_ += std::char_traits<char>::length(tok);
    }
    /// EscapedString : '"' (~[\\"] | '\\' [\\"])* '"'  (the text, quotes included)
    std::string expect_string() {
        skip();
        if (i_ >= s_.size() || s_[i_] != '"') fail("expected a string");
        const std::size_t b = i_++;
        while (i_ < s_.size() && s_[i_] != '"') {
            if (s_[i_] == '\\') {
                if (i_ + 1 >= s_.size() || (s_[i_ + 1] != '\\' && s_[i_ + 1] != '"')) fail("bad escape");
                i_ += 2;
            } else {
                ++i_;
            }
        }
        if (i_ >= s_.size()) fail("unterminated string");
        ++i_;
        return s_.substr(b, i_ - b);
    }
    [[noreturn]] void fail(const std::string& what) const {
        std::size_t line = 1, col = 1;
        for (std::size_t k = 0; k < i_ && k < s_.size(); ++k) {
            if (s_[k] == '\n') { ++line; col = 1; } else { ++col; }
        }
        throw std::invalid_argument("barbara " + std::to_string(line) + ":" + std::to_string(col) + ": " + what);
    }

    const std::string& s_;
    std::size_t i_ = 0;
};

std::string read_file(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::invalid_argument("cannot read " + path);
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

}  // namespace

Ontology Ontology::parse(const std::string& text) { return Barbara(text).parse(); }
Ontology Ontology::from_file(const std::string& path) { return parse(read_file(path)); }

// =========================================================================== OWL / RDFS

#ifdef FORMALLOGIC_HAVE_SERD
namespace {

const std::string RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const std::string RDFS = "http://www.w3.org/2000/01/rdf-schema#";
const std::string OWL = "http://www.w3.org/2002/07/owl#";
const std::string XSD = "http://www.w3.org/2001/XMLSchema#";

struct Triples {
    SerdEnv* env = nullptr;
    std::vector<std::array<std::string, 3>> t;  ///< subject, predicate, object (expanded; literals as "\"text")
};

std::string node_text(SerdEnv* env, const SerdNode* n) {
    if (!n) return {};
    if (n->type == SERD_LITERAL) return "\"" + std::string(reinterpret_cast<const char*>(n->buf), n->n_bytes);
    if (n->type == SERD_BLANK) return "_:" + std::string(reinterpret_cast<const char*>(n->buf), n->n_bytes);
    SerdNode e = serd_env_expand_node(env, n);
    std::string s = e.buf ? std::string(reinterpret_cast<const char*>(e.buf), e.n_bytes)
                          : std::string(reinterpret_cast<const char*>(n->buf), n->n_bytes);
    serd_node_free(&e);
    return s;
}

SerdStatus on_base(void* h, const SerdNode* uri) { return serd_env_set_base_uri(static_cast<Triples*>(h)->env, uri); }
SerdStatus on_prefix(void* h, const SerdNode* name, const SerdNode* uri) {
    return serd_env_set_prefix(static_cast<Triples*>(h)->env, name, uri);
}
SerdStatus on_statement(void* h, SerdStatementFlags, const SerdNode*, const SerdNode* s, const SerdNode* p,
                        const SerdNode* o, const SerdNode*, const SerdNode*) {
    auto* t = static_cast<Triples*>(h);
    t->t.push_back({node_text(t->env, s), node_text(t->env, p), node_text(t->env, o)});
    return SERD_SUCCESS;
}

std::string local_name(const std::string& iri) {
    const auto k = iri.find_last_of("#/");
    return k == std::string::npos ? iri : iri.substr(k + 1);
}

NativeType xsd_type(const std::string& iri) {
    if (iri.rfind(XSD, 0) != 0) return NativeType::STRING;
    const std::string t = iri.substr(XSD.size());
    if (t == "double" || t == "float" || t == "decimal") return NativeType::DOUBLE;
    if (t == "integer" || t == "int" || t == "long" || t == "short" || t == "byte" || t == "nonNegativeInteger" ||
        t == "positiveInteger" || t == "negativeInteger" || t == "nonPositiveInteger" || t == "unsignedInt" ||
        t == "unsignedLong")
        return NativeType::INTEGER;
    if (t == "boolean") return NativeType::BOOLEAN;
    if (t == "date" || t == "dateTime" || t == "dateTimeStamp") return NativeType::DATE;
    if (t == "gYear") return NativeType::YEAR;
    if (t == "gMonth") return NativeType::MONTH;
    if (t == "gDay") return NativeType::DAY;
    return NativeType::STRING;
}

}  // namespace

Ontology Ontology::from_rdf(const std::string& text, const std::string& name, const std::string& base_uri) {
    Triples t;
    SerdNode base = serd_node_from_string(SERD_URI, reinterpret_cast<const uint8_t*>(base_uri.c_str()));
    t.env = serd_env_new(&base);
    SerdReader* r = serd_reader_new(SERD_TURTLE, &t, nullptr, on_base, on_prefix, on_statement, nullptr);
    const SerdStatus st = serd_reader_read_string(r, reinterpret_cast<const uint8_t*>(text.c_str()));
    serd_reader_free(r);
    serd_env_free(t.env);
    if (st != SERD_SUCCESS && st != SERD_FAILURE) throw std::invalid_argument("RDF: " + std::string(reinterpret_cast<const char*>(serd_strerror(st))));

    auto label_of = [&](const std::string& iri) {
        for (const auto& [s, p, o] : t.t)
            if (s == iri && p == RDFS + "label" && !o.empty() && o[0] == '"') return o.substr(1);
        return local_name(iri);
    };
    std::vector<std::string> classes, ontologies;
    std::map<std::string, std::vector<std::string>> types;
    for (const auto& [s, p, o] : t.t)
        if (p == RDF + "type") {
            types[s].push_back(o);
            if ((o == OWL + "Class" || o == RDFS + "Class") &&
                std::find(classes.begin(), classes.end(), s) == classes.end() && s.rfind("_:", 0) != 0)
                classes.push_back(s);
            if (o == OWL + "Ontology") ontologies.push_back(s);
        }
    auto has_type = [&](const std::string& s, const std::string& ty) {
        auto it = types.find(s);
        return it != types.end() && std::find(it->second.begin(), it->second.end(), ty) != it->second.end();
    };
    std::vector<ConceptDecl> decls;
    std::map<std::string, std::size_t> at;
    for (const auto& c : classes) {
        at[c] = decls.size();
        decls.push_back({label_of(c), {}});
    }
    // properties, in document order
    std::vector<std::string> props;
    for (const auto& [s, p, o] : t.t)
        if (p == RDF + "type" &&
            (o == OWL + "DatatypeProperty" || o == OWL + "ObjectProperty" || o == RDF + "Property") &&
            std::find(props.begin(), props.end(), s) == props.end())
            props.push_back(s);
    for (const auto& prop : props) {
        std::vector<std::string> domains, ranges;
        for (const auto& [s, p, o] : t.t) {
            if (s != prop) continue;
            if (p == RDFS + "domain") domains.push_back(o);
            if (p == RDFS + "range") ranges.push_back(o);
        }
        const std::string range = ranges.empty() ? XSD + "string" : ranges.front();
        const bool to_class = at.contains(range) || has_type(prop, OWL + "ObjectProperty");
        for (const auto& d : domains) {
            auto it = at.find(d);
            if (it == at.end()) continue;
            FieldDecl f;
            f.name = label_of(prop);
            if (to_class && at.contains(range)) {
                f.target = decls[at[range]].name;
                f.list = !has_type(prop, OWL + "FunctionalProperty");
            } else {
                f.type = xsd_type(range);
            }
            decls[it->second].fields.push_back(f);
        }
    }
    std::string oname = name;
    if (oname.empty()) oname = ontologies.empty() ? "Ontology" : label_of(ontologies.front());
    return assemble(oname, decls);
}

Ontology Ontology::from_rdf_file(const std::string& path, const std::string& name) {
    return from_rdf(read_file(path), name, "file://" + path);
}
#else
Ontology Ontology::from_rdf(const std::string&, const std::string&, const std::string&) {
    throw std::logic_error("formallogic was built without serd: no RDF import");
}
Ontology Ontology::from_rdf_file(const std::string&, const std::string&) {
    throw std::logic_error("formallogic was built without serd: no RDF import");
}
#endif

}  // namespace onto
