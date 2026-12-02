// formallogic -- tests of the ontology layer: Java semantics, schema, the
// alignment (against outputs of the Java original), Numberbatch, services.
// GNU GPL v3 or later (see COPYING).
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>

#include "onto/services.hpp"

#ifndef ONTO_DATA_DIR
#error "ONTO_DATA_DIR must be defined"
#endif

static int failures = 0;
#define CHECK(c)                                                                         \
    do {                                                                                 \
        if (!(c)) {                                                                      \
            ++failures;                                                                  \
            std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c << "\n";   \
        }                                                                                \
    } while (0)

using namespace onto;

static std::string data(const std::string& f) { return std::string(ONTO_DATA_DIR) + "/" + f; }

static std::string slurp(const std::string& path) {
    std::ifstream in(path);
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

static std::string join(const std::vector<std::string>& v, const char* sep = "|") {
    std::string out;
    for (std::size_t i = 0; i < v.size(); ++i) out += (i ? sep : "") + v[i];
    return out;
}

// --------------------------------------------------------------------------- Java semantics

static void test_java() {
    // String.hashCode, measured on the JDK
    CHECK(java::hash(std::string("Name")) == 2420395);
    CHECK(java::hash(std::string("Surname")) == -188340037);
    CHECK(java::hash(std::string("Twitter Account")) == -1030095552);
    CHECK(java::hash(std::string("città")) == 94671930);
    CHECK(java::hash(std::string("日本")) == 835047);
    // HashMap / HashSet iteration orders, measured on the JDK 21
    const std::vector<std::string> ks = {"Name", "Surname", "Friend", "Follower", "Twitter Account", "Bogus", "Poggi",
                                         "User", "Anabasi", "Bonzi", "Account", "Followee", "Radius", "Center", "X",
                                         "Y", "Lat", "Lon", "città", "日本"};
    java::JMap<std::string, int> m;
    for (const auto& k : ks) m.put(k, 1);
    CHECK(join(m.keys()) == "Account|Radius|Center|User|Anabasi|Bonzi|Followee|Follower|Lon|日本|Bogus|Name|Poggi|Friend|X|"
                            "Twitter Account|Y|Surname|Lat|città");
    java::JMap<std::string, int> small;
    for (int i = 0; i < 5; ++i) small.put(ks[static_cast<std::size_t>(i)], 1);
    CHECK(join(small.keys()) == "Friend|Follower|Twitter Account|Surname|Name");
    CHECK(join(java::JMap<std::string, int>::copy_of(small).keys()) == "Follower|Twitter Account|Friend|Surname|Name");
    CHECK(join(java::JSet<std::string>::of(small.keys()).items()) == "Friend|Follower|Twitter Account|Surname|Name");
    // DoubleStream.sum
    java::Sum s;
    for (double v : {0.1, 0.2, 0.3, 1e16, 1.0, -1e16, 0.7}) s.add(v);
    CHECK(s.value() == 0.7);
    java::Sum t;
    for (int i = 0; i < 10; ++i) t.add(0.1);
    CHECK(t.value() == 1.0);
    java::Sum inf;
    for (double v : {1e308, 1e308, -1e308}) inf.add(v);
    CHECK(std::isinf(inf.value()));
    CHECK(java::to_int(2.9) == 2 && java::to_int(-2.9) == -2 && java::to_int(NAN) == 0);
    CHECK(java::compare(NAN, NAN) == 0 && java::compare(0.0, -0.0) == 1);
}

// --------------------------------------------------------------------------- schema and similarity

static void test_schema() {
    CHECK(is_subset_of(NativeType::INTEGER, NativeType::DOUBLE) == 1.1);
    CHECK(is_subset_of(NativeType::DOUBLE, NativeType::INTEGER) == 2.0);
    CHECK(is_subset_of(NativeType::BOOLEAN, NativeType::STRING) == 1.1);  // BOOLEAN → INTEGER → DOUBLE → STRING
    CHECK(is_subset_of(NativeType::LIST_STRING, NativeType::STRING, true) == 1.1);  // the original
    CHECK(as_list(NativeType::WEEK) == NativeType::WEEK);                    // sic
    CHECK(dice_bigram("France", "French") == 0.4);
    CHECK(dice_bigram("", "") == 1 && dice_bigram("a", "") == 0);
    bool threw = false;
    try {
        dice_bigram("a  b", "ab", true);  // the original throws
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    CHECK(threw);

    const Ontology fb = Ontology::from_file(data("Facebook.txt"));
    CHECK(fb.name() == "Facebook");
    CHECK(fb.concepts().size() == 3);
    CHECK(fb.check_if_ok());
    const Concept* user = fb.find("User");
    CHECK(user && user->mapping().size() == 5);
    CHECK(user->mapping().at("Friend").target == user);  // a self-reference
    CHECK(user->list_properties().contains("Friend"));
    CHECK(fb.count_concept_nodes() == 4);  // Poggi.Bogus + User.Name, Surname, Twitter Account
    // round trip
    const Ontology again = Ontology::parse(fb.to_barbara());
    CHECK(again.to_barbara() == fb.to_barbara());
    // errors
    threw = false;
    try {
        Ontology::parse("\"O\" { concept \"A\" { \"x\": CONCEPT \"B\" } }");
    } catch (const std::invalid_argument& e) {
        threw = std::string(e.what()).find("undeclared concept, B") != std::string::npos;
    }
    CHECK(threw);
    threw = false;
    try {
        Ontology::parse("\"O\" {\n concept \"A\" { \"x\": FLOAT } }");
    } catch (const std::invalid_argument& e) {
        threw = std::string(e.what()).find("barbara 2:") != std::string::npos;
    }
    CHECK(threw);
    const Ontology cyc = Ontology::parse("\"O\" { concept \"A\" { \"b\": CONCEPT \"B\" } concept \"B\" { \"a\": CONCEPT \"A\" } }");
    CHECK(!cyc.check_if_ok());
    threw = false;
    DiceDistance d;
    try {
        OntologyAlignment(cyc, fb, d);
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    CHECK(threw);
}

static void test_rdf() {
    const std::string ttl = R"(
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://example.org/shop#> .
<http://example.org/shop> a owl:Ontology ; rdfs:label "Shop" .
:Customer a owl:Class .
:Order a owl:Class .
:name a owl:DatatypeProperty ; rdfs:label "Name" ; rdfs:domain :Customer ; rdfs:range xsd:string .
:birth a owl:DatatypeProperty ; rdfs:label "Birth Year" ; rdfs:domain :Customer ; rdfs:range xsd:gYear .
:orders a owl:ObjectProperty ; rdfs:label "Orders" ; rdfs:domain :Customer ; rdfs:range :Order .
:total a owl:DatatypeProperty ; rdfs:label "Total" ; rdfs:domain :Order ; rdfs:range xsd:decimal .
:main a owl:ObjectProperty , owl:FunctionalProperty ; rdfs:label "Main" ; rdfs:domain :Order ; rdfs:range :Customer .
)";
    const Ontology o = Ontology::from_rdf(ttl);
    CHECK(o.name() == "Shop");
    const Concept* c = o.find("Customer");
    CHECK(c && c->mapping().size() == 3);
    CHECK(c->mapping().at("Name").type == NativeType::STRING);
    CHECK(c->mapping().at("Birth Year").type == NativeType::YEAR);
    CHECK(c->mapping().at("Orders").target == o.find("Order"));
    CHECK(c->list_properties().contains("Orders"));           // not functional: a list
    CHECK(!o.find("Order")->list_properties().contains("Main"));  // functional
    CHECK(o.find("Order")->mapping().at("Total").type == NativeType::DOUBLE);
    CHECK(!o.check_if_ok());  // Customer ↔ Order is a cycle: the alignment refuses it
}

// --------------------------------------------------------------------------- the alignment, against the Java original

static std::string run_all(const Ontology& a, const Ontology& b, bool java_compat) {
    std::ostringstream os;
    DiceDistance e(java_compat);
    try {
        for (bool refine : {false, true})
            for (bool before : {false, true}) {
                OntologyAlignment al(a, b, e, {java_compat});
                const auto res = al.run(refine, before);
                os << "RUN refine=" << (refine ? "true" : "false") << " before=" << (before ? "true" : "false") << "\n";
                for (const auto& line : res.lines()) os << line << "\n";
            }
    } catch (const std::runtime_error& ex) {
        const std::string w = ex.what();
        os << "EXCEPTION " << (w.find("ClassCastException") != std::string::npos ? "ClassCastException" : "NullPointerException")
           << "\n";
    }
    return os.str();
}

static std::string run_all(const std::string& l, const std::string& r, bool java_compat = true) {
    return run_all(Ontology::from_file(l), Ontology::from_file(r), java_compat);
}

static void test_against_java() {
    const std::vector<std::pair<std::string, std::string>> pairs = {
        {"Facebook", "Twitter"}, {"Twitter", "Facebook"}, {"Shop", "Store"}, {"Store", "Shop"},
        {"Geo", "Shapes"}, {"Shapes", "Geo"}, {"Facebook", "Facebook"}, {"Shop", "Shapes"}};
    for (const auto& [l, r] : pairs) {
        const bool same = run_all(data(l + ".txt"), data(r + ".txt")) == slurp(data(l + "__" + r + ".expected"));
        if (!same) std::cerr << "differs from Java: " << l << " " << r << "\n";
        CHECK(same);
    }
    int exceptions = 0;
    for (int i = 0; i < 60; ++i) {
        const std::string n = std::to_string(i);
        const std::string expected = slurp(data("rand_" + n + ".expected"));
        exceptions += expected.find("EXCEPTION") != std::string::npos;
        const bool same = run_all(data("rand_L" + n + ".txt"), data("rand_R" + n + ".txt")) == expected;
        if (!same) std::cerr << "differs from Java: random pair " << i << "\n";
        CHECK(same);
    }
    CHECK(exceptions > 0);  // the original's exceptions are reproduced too
    // the flow network
    DiceDistance e(true);
    const Ontology a = Ontology::from_file(data("Facebook.txt")), b = Ontology::from_file(data("Twitter.txt"));
    OntologyAlignment al(a, b, e, {true});
    const std::string dot = al.dot();
    CHECK(dot.find("Facebook_User_Twitter_Account") != std::string::npos);
    CHECK(!al.field_matrix().rows().empty());
}

/// The corrected alignment (the default).
static Ontology shuffled(const Ontology& o) {
    auto decls = o.declarations();
    std::reverse(decls.begin(), decls.end());
    for (auto& d : decls) std::rotate(d.fields.begin(), d.fields.begin() + static_cast<std::ptrdiff_t>(d.fields.size() / 2), d.fields.end());
    return Ontology::assemble(o.name(), decls);
}

static void test_corrected() {
    // lists do not convert to STRING; they convert element-wise
    CHECK(is_subset_of(NativeType::LIST_STRING, NativeType::STRING) == 2.0);
    CHECK(is_subset_of(NativeType::LIST_STRING, NativeType::STRING, true) == 1.1);
    CHECK(is_subset_of(NativeType::LIST_INTEGER, NativeType::LIST_DOUBLE) == 1.1);
    CHECK(is_subset_of(NativeType::LIST_BOOLEAN, NativeType::LIST_DOUBLE) == 1.1);
    CHECK(is_subset_of(NativeType::LIST_DOUBLE, NativeType::LIST_INTEGER) == 2.0);
    CHECK(is_subset_of(NativeType::INTEGER, NativeType::LIST_DOUBLE) == 1.1);  // INTEGER → LIST_INTEGER → LIST_DOUBLE
    // empty words are skipped
    CHECK(dice_bigram("a  b", "ab") == dice_bigram("a b", "ab"));
    CHECK(dice_bigram(" Twitter  Account", "Twitter Account") == 1.0);
    // field pairs are deduplicated per concept: B.Name ↔ Y.Account gets its edge
    const Ontology l = Ontology::parse(R"("L" { concept "A" { "Name": STRING } concept "B" { "Name": STRING } })");
    const Ontology r = Ontology::parse(R"("R" { concept "X" { "Account": STRING } concept "Y" { "Account": STRING } })");
    DiceDistance e;
    OntologyAlignment fixed(l, r, e);
    const std::string dot = fixed.dot();
    for (const char* edge : {"L_A_Name -> R_X_Account", "L_A_Name -> R_Y_Account", "L_B_Name -> R_X_Account", "L_B_Name -> R_Y_Account"})
        CHECK(dot.find(edge) != std::string::npos);
    DiceDistance ej(true);
    OntologyAlignment original(l, r, ej, {true});
    const std::string dj = original.dot();
    CHECK(dj.find("L_B_Name -> R_Y_Account") == std::string::npos);  // the original skips it
    // no exception where the original throws (the right fields are classified in the right concept),
    // and the result does not depend on the order of the declarations
    int was_exception = 0;
    for (int i = 0; i < 60; ++i) {
        const std::string n = std::to_string(i);
        const Ontology a = Ontology::from_file(data("rand_L" + n + ".txt")), b = Ontology::from_file(data("rand_R" + n + ".txt"));
        const std::string out = run_all(a, b, false);
        CHECK(out.find("EXCEPTION") == std::string::npos);
        was_exception += slurp(data("rand_" + n + ".expected")).find("EXCEPTION") != std::string::npos;
        const bool invariant = run_all(shuffled(a), shuffled(b), false) == out;
        if (!invariant) std::cerr << "order-dependent: random pair " << i << "\n";
        CHECK(invariant);
    }
    CHECK(was_exception > 0);
    for (const char* p : {"Facebook", "Twitter", "Shop", "Store", "Geo", "Shapes"}) {
        const Ontology a = Ontology::from_file(data(std::string(p) + ".txt"));
        CHECK(run_all(shuffled(a), a, false) == run_all(a, a, false));
    }
}

static void test_numberbatch() {
    Numberbatch nb(data("numberbatch-mini.txt.gz"));
    CHECK(nb.size() == 25);
    const char* w[] = {"Twitter Account", "Account", "Surname", "Name", "Full Name", "Customer", "Client",
                       "Unit Price", "Price", "Mail", "Email", "Followee", "Follower", "zzz"};
    std::ostringstream os;
    for (auto p : w)
        for (auto q : w) {
            char buf[256];
            std::snprintf(buf, sizeof buf, "%s|%s|%.12f\n", p, q, nb.normalised_distance(p, q));
            os << buf;
        }
    CHECK(os.str() == slurp(data("numberbatch.expected")));  // ConceptNet5SingleConceptSimilarity, on the JDK
}

static void test_numberbatch_multilingual() {
    // the multilingual format: /c/<language>/<word>
    const std::string path = "numberbatch-multi-test.txt";
    {
        std::ofstream out(path);
        out << "4 3\n/c/en/twitter_account 1 0 0\n/c/en/account 0.9 0.1 0\n/c/it/conto 0 1 0\n/c/en/user/n 0 0 1\n";
    }
    Numberbatch en(path, "en");
    CHECK(en.size() == 3);
    CHECK(en.vector("twitter account") != nullptr && en.vector("user") != nullptr && en.vector("conto") == nullptr);
    Numberbatch all(path);
    CHECK(all.size() == 4 && all.vector("conto") != nullptr);
    CHECK(en.normalised_distance("Account", "Account") < 1e-12);
    CHECK(en.normalised_distance("User", "Account") > 0.9);
    std::remove(path.c_str());
}

/// Multi-word names: the average of the words' vectors.
static void test_numberbatch_phrases() {
    const std::string path = "numberbatch-phrases-test.txt";
    {
        std::ofstream out(path);
        out << "6 3\naverage 1 0 0\nmean 0.95 0.05 0\nrating 0 1 0\nstars 0.05 0.95 0\nitem 0 0 1\nrevenue 0.7 -0.7 0\n";
    }
    Numberbatch lookup(path), average(path, "", 0.8, Numberbatch::Phrases::average);
    // neither phrase is in the vocabulary: the original lookup finds no vector
    CHECK(lookup.normalised_distance("average rating", "mean stars") == 1.0);
    CHECK(!lookup.phrase_vector("zzz qqq").has_value());
    // averaging the words: (average + rating) / 2 against (mean + stars) / 2
    const double d = average.normalised_distance("average rating", "mean stars");
    CHECK(d < 0.01);
    CHECK(average.normalised_distance("average rating", "item") > 0.9);
    CHECK(average.normalised_distance("mean_stars", "average rating") < 0.01);   // identifiers too
    CHECK(average.normalised_distance("Average Ratings", "mean stars") < 0.01);  // "ratings": closest entry "rating"
    // single words in the vocabulary: the original similarity is kept
    CHECK(average.normalised_distance("mean", "average") == lookup.normalised_distance("mean", "average"));
    std::remove(path.c_str());
}

static void test_matrix() {
    LabelledMatrix::Builder b;
    b.put("a", "x", 1);
    b.put("b", "y", 2);
    auto m = b.generate({"a", "b"}, {"x", "y"});
    CHECK(m.has_value());
    CHECK(!b.generate({"a"}, {"x", "y"}).has_value());
    auto t = m->transpose();
    auto p = m->mult(t);
    CHECK(p && p->get("a", "a") == 1 && p->get("b", "b") == 4 && p->get("a", "b") == 0);
    CHECK(!m->mult(*m).has_value() || m->cols() == m->rows());
}

// --------------------------------------------------------------------------- services

using namespace onto::svc;
using mdf::Number;
using mdf::Var;

static std::set<std::string> finals(const amb::arch::Compiled& c, amb::nat x, const std::vector<Number>& in) {
    auto g = amb::concrete_lts(c.system, c.defs, c.regs, in, 200000);
    CHECK(g.complete);
    std::set<std::string> out;
    std::set<size_t> has;
    for (const auto& r : g.lts.R) has.insert(r.src);
    for (size_t q = 0; q < g.states.size(); ++q)
        if (!has.contains(q)) {
            auto it = g.states[q]->store.find(x);
            out.insert(it == g.states[q]->store.end() ? "unset" : it->second.to_string());
        }
    return out;
}

static amb::nat client_result(const amb::arch::Architecture& a, const std::string& name) {
    for (const auto& c : a.clients())
        if (c.name == name) return *c.result;
    throw std::logic_error("no client");
}

/// Geometry (in Back) and App (in Front): direct calls, exact probes, discovery.
static void test_discovery() {
    DiceDistance e;
    ServiceArchitecture s(e);
    s.location("Front");
    s.location("Back");
    s.service("Geometry", "Back", Ontology::parse("\"Geo\" { concept \"Circle\" { \"Radius\": DOUBLE } }"));
    const amb::nat r = s.local("Geometry", "radius");
    const amb::nat w = s.local("Geometry", "width"), h = s.local("Geometry", "height");
    s.define("Geometry", Function{"circle_area", {{"radius", r}}, stm(amb::arch::skip()), Var(r) * Var(r) * mdf::Int(3), {}, {}});
    s.define("Geometry", Function{"rectangle_area", {{"width", w}, {"height", h}}, stm(amb::arch::skip()), Var(w) * Var(h), {}, {}});
    // the header of a function is a concept: parameters, then name_result
    const ConceptDecl hd = s.header("Geometry", "rectangle_area");
    CHECK(hd.name == "rectangle_area" && hd.fields.size() == 3 && hd.fields[2].name == "rectangle_area_result");
    CHECK(s.api_ontology("Geometry").find("circle_area") != nullptr);

    s.service("App", "Front", Ontology::parse("\"AppOnto\" { concept \"Disk\" { \"Radius Length\": DOUBLE } }"));
    const amb::nat in = s.local("App", "in"), x = s.local("App", "x"), y = s.local("App", "y"), z = s.local("App", "z");
    s.define("App", Function{"compute", {{"in", in}},
                             seq({
                                 // discovery: no function is called "area of circle"
                                 probe(x, "area of circle", {{"radius", Var(in)}}),
                                 // an exact match: same name, same argument names (in another order)
                                 probe(y, "rectangle_area", {{"height", Var(in)}, {"width", mdf::Int(2)}}),
                                 // a direct call stays a direct call
                                 stm(amb::arch::call(z, "Geometry", "circle_area", {mdf::Int(1)})),
                             }),
                             Var(x) + Var(y) + Var(z), {}, {}});
    s.client("user", "App", "compute");
    const auto arch = s.lower();
    CHECK(s.discoveries().size() == 2);
    const Discovery& d0 = s.discoveries()[0];
    CHECK(!d0.exact && d0.chosen == "Geometry.circle_area");
    CHECK(d0.mapping.size() == 1 && d0.mapping[0] == std::make_pair(std::string("radius"), std::string("radius")));
    CHECK(std::isfinite(d0.cost));
    const Discovery& d1 = s.discoveries()[1];
    CHECK(d1.exact && d1.chosen == "Geometry.rectangle_area" && d1.cost == 0);
    // everything is static: the deployed system has only calls
    auto c = arch.compile();
    CHECK(c.control.ok);
    // 3·5² + 5·2 + 3·1² = 88
    CHECK(finals(c, client_result(arch, "user"), {Number(5)}) == (std::set<std::string>{"88"}));
}

/// A threshold on the alignment cost, and a refused integration.
static void test_refusal() {
    DiceDistance e;
    for (int variant = 0; variant < 2; ++variant) {
        ServiceArchitecture s(e);
        s.location("L");
        s.service("Geometry", "L");
        const amb::nat r = s.local("Geometry", "radius");
        s.define("Geometry", Function{"circle_area", {{"radius", r}}, stm(amb::arch::skip()), Var(r), {}, {}});
        s.service("App", "L");
        const amb::nat x = s.local("App", "x");
        if (variant == 0) {
            s.max_cost(0.01);  // the discovered alignment costs more than that
            s.define("App", Function{"f", {}, probe(x, "area of circle", {{"radius", mdf::Int(1)}}), Var(x), {}, {}});
        } else {
            // nothing aligns: a parameter receives no argument
            s.define("App", Function{"f", {}, probe(x, "qqq", {{"zzz", mdf::Int(1)}}), Var(x), {}, {}});
        }
        bool refused = false;
        try {
            s.lower();
        } catch (const std::invalid_argument& ex) {
            refused = std::string(ex.what()).find("integration refused") != std::string::npos;
            if (!refused) std::cerr << ex.what() << "\n";
        }
        CHECK(refused);
    }
}

/// Records across ontologies: the element correspondence of the alignment.
static void test_records() {
    DiceDistance e;
    ServiceArchitecture s(e);
    s.location("Social");
    s.location("Micro");
    s.service("FB", "Social", Ontology::parse(R"("Facebook" { concept "User" { "Name": INTEGER "Surname": DOUBLE "Twitter Account": INTEGER } })"));
    s.service("X", "Micro", Ontology::parse(R"("X" { concept "User" { "Account": INTEGER } })"));
    const Record u = s.record("X", "u", "User");
    CHECK(u.fields.size() == 1 && u.fields[0].first == "Account");
    s.define("X", Function{"lookup", {{"u", u}}, stm(amb::arch::skip()), Var(*u.field("Account")) + mdf::Int(1), {}, {}});
    const Record me = s.record("FB", "me", "User");
    CHECK(me.fields.size() == 3);
    const amb::nat id = s.local("FB", "id", NativeType::INTEGER), res = s.local("FB", "res", NativeType::INTEGER);
    s.define("FB", Function{"share", {{"id", id}},
                            seq({stm(amb::arch::assign(*me.field("Name"), mdf::Int(0))),
                                 stm(amb::arch::assign(*me.field("Surname"), mdf::Int(0))),
                                 stm(amb::arch::assign(*me.field("Twitter Account"), Var(id))),
                                 call(res, "X", "lookup", {me})}),
                            Var(res), {}, {}});
    s.client("c", "FB", "share");
    const auto arch = s.lower();
    CHECK(s.record_mappings().size() == 1);
    const RecordMapping& m = s.record_mappings()[0];
    CHECK(m.from == "Facebook.User" && m.to == "X.User");
    CHECK(m.fields.size() == 1 && m.fields[0] == std::make_pair(std::string("Account"), std::string("Twitter Account")));
    auto c = arch.compile();
    CHECK(finals(c, client_result(arch, "c"), {Number(41)}) == (std::set<std::string>{"42"}));
    // a record where a scalar is expected is rejected
    ServiceArchitecture bad(e);
    bad.location("L");
    bad.service("X", "L", Ontology::parse(R"("X" { concept "User" { "Account": INTEGER } })"));
    const amb::nat p = bad.local("X", "p");
    bad.define("X", Function{"g", {{"p", p}}, stm(amb::arch::skip()), Var(p), {}, {}});
    const Record v = bad.record("X", "v", "User");
    const amb::nat q = bad.local("X", "q");
    bad.service("Y", "L");
    bad.define("X", Function{"h", {}, call(q, "X", "g", {v}), Var(q), {}, {}});
    bool threw = false;
    try {
        bad.lower();
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    CHECK(threw);
}

/// Alignment is pairwise and directional, following the calls.
static void test_directions() {
    DiceDistance e;
    ServiceArchitecture s(e);
    s.location("L1");
    s.location("L2");
    s.service("A", "L1", Ontology::parse(R"("OA" { concept "Person" { "Name": STRING "Age": INTEGER } })"));
    s.service("B", "L2", Ontology::parse(R"("OB" { concept "Human" { "Full Name": STRING "Years": INTEGER "Email": STRING } })"));
    const amb::nat a1 = s.local("A", "a1"), a2 = s.local("A", "a2"), ax = s.local("A", "ax");
    const amb::nat b1 = s.local("B", "b1"), b2 = s.local("B", "b2"), bx = s.local("B", "bx");
    // A.f calls B.g, and B.h calls A.k: two directions, two alignments
    s.define("B", Function{"g", {{"b1", b1}}, stm(amb::arch::skip()), Var(b1), {}, {}});
    s.define("A", Function{"k", {{"a2", a2}}, stm(amb::arch::skip()), Var(a2), {}, {}});
    s.define("A", Function{"f", {{"a1", a1}}, stm(amb::arch::call(ax, "B", "g", {Var(a1)})), Var(ax), {}, {}});
    s.define("B", Function{"h", {{"b2", b2}}, stm(amb::arch::call(bx, "A", "k", {Var(b2)})), Var(bx), {}, {}});
    s.lower();
    const auto& ca = s.call_alignments();
    CHECK(ca.size() == 2);
    CHECK(ca[0].caller == "A" && ca[0].callee == "B" && ca[0].calls == std::vector<std::string>{"A.f -> B.g"});
    CHECK(ca[1].caller == "B" && ca[1].callee == "A" && ca[1].calls == std::vector<std::string>{"B.h -> A.k"});
    CHECK(ca[0].alignment->source() == "OA" && ca[0].alignment->target() == "OB");
    CHECK(ca[1].alignment->source() == "OB" && ca[1].alignment->target() == "OA");
    CHECK(ca[0].alignment->lines() != ca[1].alignment->lines());  // not symmetric
}

int main() {
    test_java();
    test_schema();
    test_rdf();
    test_against_java();
    test_corrected();
    test_numberbatch();
    test_numberbatch_multilingual();
    test_numberbatch_phrases();
    test_matrix();
    test_discovery();
    test_refusal();
    test_records();
    test_directions();
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "onto tests passed\n";
    return 0;
}
