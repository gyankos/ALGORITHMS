// formallogic -- tests of the orchestration language: the parser (against the
// grammar's rules), the driver (composition, pruning, verification,
// properties, pathways) and the certified cost.
// GNU GPL v3 or later (see COPYING).
#include <algorithm>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

#include "spec/spec.hpp"
#include "spec/declare.hpp"
#include "spec/tbox.hpp"
#include "spec/polyhedra.hpp"
#include "spec/generate.hpp"
#include "spec/place.hpp"
#include "spec/ide.hpp"
#include <functional>
#include <set>

static int failures = 0;
#define CHECK(c)                                                                         \
    do {                                                                                 \
        if (!(c)) {                                                                      \
            std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c << "\n"; \
            ++failures;                                                                  \
        }                                                                                \
    } while (0)

static std::string read(const std::string& name) {
    std::ifstream in(std::string(SPEC_DIR) + "/" + name);
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

static std::string replace(std::string s, const std::string& from, const std::string& to) {
    const auto at = s.find(from);
    if (at == std::string::npos) {
        std::cerr << "test bug: no \"" << from << "\"\n";
        ++failures;
        return s;
    }
    return s.replace(at, from.size(), to);
}

static bool parse_fails_at(const std::string& text, int line) {
    try {
        spec::parse(text);
    } catch (const spec::ParseError& e) {
        if (e.line != line) std::cerr << "  (failed at " << e.what() << ")\n";
        return e.line == line;
    }
    return false;
}

static void test_parser() {
    const auto mesh = spec::parse(read("data_mesh.orch"));
    CHECK(mesh.name == "DataMesh");
    CHECK(mesh.ontologies.size() == 6);
    CHECK(mesh.locations.size() == 6);
    CHECK(mesh.services.size() == 6);
    CHECK(mesh.intents.size() == 3);
    CHECK(mesh.pathways.size() == 4);
    CHECK(mesh.properties.size() == 10);
    CHECK(mesh.tariff && *mesh.tariff == spec::Rational(mdf::BigInt(1), mdf::BigInt(100)));
    CHECK(mesh.locations[1].variables[0].exact);
    CHECK(mesh.ontologies[0].text.find("concept \"Sale\"") != std::string::npos);
    CHECK(mesh.properties[3].to_string() == "always [action \"abort:\"] ff");
    CHECK(mesh.pathways[3].to_string() == "leadsto Social.post_review -> Learning.learn");
    // pathways are HML formulas (the LTLf of Chondamrongkul & Sun, in HML with the path modalities)
    CHECK(mesh.pathways[0].formula().to_string() == "eventually <link Gateway -> Enterprise> tt");
    CHECK(mesh.pathways[2].formula().to_string() == "always [link Gateway -> Reports] ff");
    CHECK(mesh.pathways[3].formula().to_string() ==
          "always [call Social.post_review] eventually <call Learning.learn> tt");
    {
        spec::Pathway d{spec::Pathway::Kind::disable, "", "Reports"};
        CHECK(d.formula().to_string() == "always [call Reports] ff");
    }
    // the modalities nest, and bind an atom
    {
        const auto q = spec::parse("architecture Q; property p : always ([link u -> S.f] eventually <return S> tt and possibly <-> tt) or ff;");
        CHECK(q.properties[0].formula.kind == spec::Hml::Kind::disjunction);
        CHECK(q.properties[0].formula.kids[0].kind == spec::Hml::Kind::always);
        CHECK(q.properties[0].to_string() == "(always ([link u -> S.f] eventually <return S> tt and possibly <-> tt) or ff)");
    }
    // data conditions: in a property, on the whole orchestration; `in` as in the contracts
    {
        const auto q = spec::parse("architecture Q; property p : always { L.x in [0, 5) && u.result != 1 } and [-] { S.f.p > 2 };");
        const auto& f = q.properties[0].formula;
        CHECK(f.kind == spec::Hml::Kind::conjunction && f.kids[0].kind == spec::Hml::Kind::always);
        CHECK(f.kids[0].kids[0].kind == spec::Hml::Kind::data);
        CHECK(f.kids[0].kids[0].data.kids[0].kind == spec::Cond::Kind::member);
        CHECK(f.kids[0].kids[0].data.kids[0].sides[0].target.path == (std::vector<std::string>{"L", "x"}));
        CHECK(q.properties[0].to_string() == "(always { (L.x in [0, 5) && u.result != 1) } and [-] { S.f.p > 2 })");
    }
    // the actions
    {
        using K = spec::ActionSpec::Kind;
        const std::string l = "Front: τ⟨call:Till.checkout⟩ @link:alice->Till.checkout {Till.checkout.items:=4}";
        CHECK((spec::ActionSpec{K::link, "alice", "Till"}.matches(l)));
        CHECK((spec::ActionSpec{K::link, "alice", "Till.checkout"}.matches(l)));
        CHECK(!(spec::ActionSpec{K::link, "alice", "Till.check"}.matches(l)));
        CHECK(!(spec::ActionSpec{K::link, "bob", "Till"}.matches(l)));
        CHECK((spec::ActionSpec{K::call, "Till", ""}.matches(l)));
        CHECK((spec::ActionSpec{K::call, "Till.checkout", ""}.matches(l)));
        CHECK(!(spec::ActionSpec{K::call, "Til", ""}.matches(l)));
        CHECK(!(spec::ActionSpec{K::ret, "Till", ""}.matches(l)));
    }

    const auto shop = spec::parse(read("shop.orch"));
    CHECK(shop.threshold && *shop.threshold == 2);
    CHECK(shop.services[0].functions[0].contract.size() == 2);
    CHECK(shop.services[0].functions[0].body[2].kind == spec::Statement::Kind::loop);
    CHECK(shop.properties[3].to_string() == "possibly <call Warehouse.take> tt");
    CHECK(shop.properties[4].to_string() == "always [link alice -> Warehouse, link bob -> Warehouse] ff");

    CHECK(spec::decimal("0.25") == spec::Rational(mdf::BigInt(1), mdf::BigInt(4)));
    CHECK(spec::decimal("12") == spec::Rational(mdf::BigInt(12)));

    // the precedence of the conditions and expressions
    const auto p = spec::parse(
        "architecture P; location L; service S at L { local x : INTEGER; function f() {"
        " if (!(x + 1) * 2 > 3 && x < 1 || (x == 2)) { x := -x / 2 - 1; } return x; } }");
    const auto& c = p.services[0].functions[0].body[0].cond;
    CHECK(c.kind == spec::Cond::Kind::disjunction);
    CHECK(c.kids[0].kind == spec::Cond::Kind::conjunction);
    CHECK(c.kids[0].kids[0].kind == spec::Cond::Kind::negation);
    CHECK(c.kids[1].kind == spec::Cond::Kind::compare);  // (x == 2): a parenthesised condition
    const auto& e = p.services[0].functions[0].body[0].body[0].value;
    CHECK(e.kind == spec::Expr::Kind::binary && e.op == '-');
    CHECK(e.kids[0].op == '/' && e.kids[0].kids[0].kind == spec::Expr::Kind::neg);

    // errors, with their position
    CHECK(parse_fails_at("architecture A;\nlocation L {\n  var call : INTEGER;\n}", 3));  // a keyword is not an ID
    CHECK(parse_fails_at("architecture A;\n\nintent u : S.f(1, );", 3));
    CHECK(parse_fails_at("architecture A;\nproperty p : always <event \"x\" tt;", 2));
    CHECK(parse_fails_at("architecture A;\nlocation L { var x : INTEGER in [0, 1; }", 2));
    CHECK(parse_fails_at("architecture A;\n/* never closed", 2));
    CHECK(parse_fails_at("architecture A;\nlocation L #", 2));
}

static void test_certified() {
    const auto r = spec::run(spec::parse(read("shop.orch")));
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.composed && r.verified && r.deadlock_free && r.properties_hold && r.certified);
    CHECK(r.discoveries.size() == 1 && r.discoveries[0].find("-> Warehouse.take [discovered") != std::string::npos);
    CHECK(r.intents.size() == 2);
    for (const auto& i : r.intents) {
        CHECK(i.big_o == "O(items)");
        CHECK(i.measured_min == i.measured_max);          // one path: no branch taken differently
        CHECK(static_cast<double>(i.measured_max) == i.bound);  // the bound is exact here
        CHECK(std::abs(i.fee - 0.002 * i.bound) < 1e-12);
        CHECK(i.worst == 18 * 10 + 19);                   // items = 10
    }
    CHECK(r.intents[0].bound == 18 * 4 + 19);
    CHECK(r.intents[0].outputs == std::vector<std::string>{"8"});
    CHECK(r.intents[1].outputs == std::vector<std::string>{"6"});
    bool take = false;
    for (const auto& f : r.functions)
        if (f.function == "Warehouse.take") take = f.big_o == "O(1)" && f.worst == 4;
    CHECK(take);
    CHECK(r.to_string().find("fee: 0.182") != std::string::npos);
    // the messages between locations, by the same labels: a request and a reply per remote call
    for (const auto& i : r.intents) {
        CHECK(i.messages == "2·max(0, items) + 2" && i.messages_big_o == "O(items)");
        CHECK(i.messages_worst == 22);                    // items = 10
        CHECK(i.messages_measured_min == i.messages_measured_max);
        CHECK(static_cast<double>(i.messages_measured_max) == i.messages_bound);  // exact here too
    }
    CHECK(r.intents[0].messages_bound == 10 && r.intents[1].messages_bound == 6);
}

static void test_refused() {
    const std::string shop = read("shop.orch");
    // the only candidate pruned: the probe has no viable alignment
    for (const char* w : {"require Till -> Warehouse;\n  forbid Till -> Warehouse;", "require Till -> Warehouse;\n  disable Warehouse;"}) {
        const auto r = spec::run(spec::parse(replace(shop, "require Till -> Warehouse;", w)));
        CHECK(!r.composed && !r.certified);
        CHECK(!r.errors.empty() && r.errors[0].find("composition refused") != std::string::npos);
        CHECK(r.discoveries.size() == 1 && r.discoveries[0].find("pruned") != std::string::npos);
    }
    // a threshold below the alignment cost
    {
        const auto r = spec::run(spec::parse(replace(shop, "threshold 2;", "threshold 0.1;")));
        CHECK(!r.composed);
    }
    // a direct call over a forbidden connection
    {
        auto t = replace(shop, "got := probe \"take item\"(amount = each);", "got := call Warehouse.take(each);");
        t = replace(t, "require Till -> Warehouse;", "forbid Till -> Warehouse;");
        const auto r = spec::run(spec::parse(t));
        CHECK(!r.composed);
        CHECK(!r.errors.empty() && r.errors[0].find("pathway forbidden") != std::string::npos);
    }
}

static void test_not_correct() {
    const std::string shop = read("shop.orch");
    // an unproven contract: each may be 5, take requires at most 3
    {
        const auto r = spec::run(spec::parse(replace(shop, "requires each in [1, 3] exact;", "requires each in [1, 5] exact;")));
        CHECK(r.composed && !r.verified && !r.certified);
        CHECK(!r.unproven.empty());
        CHECK(r.functions.empty());  // no certification
    }
    // an intent's data outside the contract: its run aborts
    {
        const auto r = spec::run(spec::parse(replace(shop, "intent bob : Till.checkout(2, 3);", "intent bob : Till.checkout(11, 3);")));
        CHECK(r.verified && r.aborted > 0 && !r.certified);
    }
    // a property that fails, with a counterexample
    {
        const auto r = spec::run(spec::parse(replace(shop, "property takes : possibly <call Warehouse.take> tt;",
                                                     "property never_takes : always [call Warehouse.take] ff;")));
        CHECK(!r.properties_hold && !r.certified);
        CHECK(r.properties[3].detail.find("call:Warehouse.take") != std::string::npos);
    }
    // eventually: a run where it never happens (only bob's run takes if alice buys nothing)
    {
        auto t = replace(shop, "intent alice : Till.checkout(4, 2);", "intent alice : Till.checkout(0, 2);");
        t = replace(t, "intent bob : Till.checkout(2, 3);", "intent bob : Till.checkout(0, 3);");
        t = replace(t, "property takes : possibly <call Warehouse.take> tt;", "property takes : eventually <call Warehouse.take> tt;");
        const auto r = spec::run(spec::parse(t));
        CHECK(!r.properties_hold);
        CHECK(r.properties[3].detail.find("a run ends without <call Warehouse.take> tt") != std::string::npos);
    }
    // pathways from a user, and by service or by function
    {
        const auto r = spec::run(spec::parse(replace(shop, "require Till -> Warehouse;",
            "require alice -> Till;\n  require Till.checkout -> Warehouse.take;\n  leadsto Till -> Warehouse;")));
        CHECK(r.certified && r.pathways.size() == 3);
    }
    // pathways: a connection never used; a call never followed by another
    {
        auto t = replace(shop, "require Till -> Warehouse;", "require Warehouse -> Till;\n  leadsto Warehouse.take -> Till.checkout;");
        const auto r = spec::run(spec::parse(t));
        CHECK(r.pathways.size() == 2 && !r.pathways[0].holds && !r.pathways[1].holds && !r.certified);
        CHECK(r.pathways[0].detail.find("a run ends without <link Warehouse -> Till> tt") != std::string::npos);
        CHECK(r.pathways[1].detail.find("then ") != std::string::npos);  // the call of Warehouse.take, then a run without Till.checkout
    }
    // an intent that does not match its function
    {
        const auto r = spec::run(spec::parse(replace(shop, "intent bob : Till.checkout(2, 3);", "intent bob : Till.checkout(2);")));
        CHECK(!r.composed && r.errors[0].find("1 value(s) for the 2 parameter(s)") != std::string::npos);
    }
    // an unknown variable
    {
        const auto r = spec::run(spec::parse(replace(shop, "total := total + got;", "total := total + gone;")));
        CHECK(!r.composed && r.errors[0].find("unknown variable gone") != std::string::npos);
    }
}

/// Records across ontologies, and the HML operators.
/// HML modulo the data, on the shop.
static void test_data_conditions() {
    const std::string shop = read("shop.orch");
    const std::string props = R"(property stock_ok : always { Back.stock in [0, 100] };
property balanced_at_the_end : eventually { Back.stock + Back.sold == 100 && Back.sold > 0 };
property all_sold : eventually { Back.sold == 14 && alice.result == 8 && bob.result == 6 };
property counted : always [call Warehouse.take] eventually { Till.i >= 1 };
property data_of_users : eventually { alice.items == 4 && !(bob.items == 4) };
)";
    {
        const auto r = spec::run(spec::parse(shop + props));
        if (!r.certified) std::cerr << r.to_string();
        CHECK(r.certified);
    }
    // failing: with a counterexample ending where the condition is false
    {
        const auto r = spec::run(spec::parse(shop + "property never_low : always { Back.stock > 90 };\n"));
        CHECK(!r.certified && !r.properties.back().holds);
        CHECK(r.properties.back().detail.find("Back.stock:=") != std::string::npos);
    }
    // the states between two updates are visible: stock + sold is not always 100
    {
        const auto r = spec::run(spec::parse(shop + "property balanced : always { Back.stock + Back.sold == 100 };\n"));
        CHECK(!r.properties.back().holds && r.properties.back().detail.find("{Back.stock:=98}") != std::string::npos);
    }
    // an undefined variable: the condition does not hold (the answer comes at the end)
    {
        const auto r = spec::run(spec::parse(shop + "property early : always { alice.result >= 0 };\n"));
        CHECK(!r.properties.back().holds);
    }
    // an unknown variable: the property fails, saying why
    {
        const auto r = spec::run(spec::parse(shop + "property bad : always { Back.nothing == 0 };\n"));
        CHECK(!r.properties.back().holds && r.properties.back().detail.find("unknown variable Back.nothing") != std::string::npos);
    }
    // `in` in a function's body, as in the contracts
    {
        const auto r = spec::run(spec::parse(replace(shop, "if (stock >= amount) {", "if (stock - amount in [0, inf)) {")));
        CHECK(r.composed && r.intents[0].outputs == std::vector<std::string>{"8"});
    }
    // qualified names stay out of the bodies
    {
        const auto r = spec::run(spec::parse(replace(shop, "total := total + got;", "total := total + Back.stock.x;")));
        CHECK(!r.composed && r.errors[0].find("only for the data conditions") != std::string::npos);
    }
}

static void test_records_and_hml() {
    const std::string text = read("records.orch");
    const auto r = spec::run(spec::parse(text));
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified);
    CHECK(r.intents[0].outputs == std::vector<std::string>{"7"});
}

// ---------------------------------------------------------------- Declare: T and the graph, against the definitions

/// The Declare templates on a trace of steps 'a', 'b', 'o' (another step), by their definitions.
static bool declare_holds(const std::string& t, const std::string& w, std::size_t n = 1) {
    auto count = [&](char c) { return static_cast<std::size_t>(std::count(w.begin(), w.end(), c)); };
    auto has = [&](char c) { return count(c) > 0; };
    const std::size_t L = w.size();
    if (t == "Init") return L > 0 && w[0] == 'a';
    if (t == "End") return L > 0 && w[L - 1] == 'a';
    if (t == "Existence") return count('a') >= n;
    if (t == "Absence") return count('a') < n;
    if (t == "Exactly") return count('a') == n;
    if (t == "Precedence") {  // no b before the first a
        for (char c : w) {
            if (c == 'a') return true;
            if (c == 'b') return false;
        }
        return true;
    }
    if (t == "ChainPrecedence") {  // every a (but at 0) is immediately preceded by a b
        for (std::size_t i = 1; i < L; ++i)
            if (w[i] == 'a' && w[i - 1] != 'b') return false;
        return true;
    }
    if (t == "Response") {
        for (std::size_t i = 0; i < L; ++i)
            if (w[i] == 'a' && w.find('b', i) == std::string::npos) return false;
        return true;
    }
    if (t == "ChainResponse") {
        for (std::size_t i = 0; i < L; ++i)
            if (w[i] == 'a' && (i + 1 == L || w[i + 1] != 'b')) return false;
        return true;
    }
    if (t == "RespExistence") return !has('a') || has('b');
    if (t == "CoExistence") return has('a') == has('b');
    if (t == "Succession") return declare_holds("Precedence", w) && declare_holds("Response", w);
    if (t == "ChainSuccession") {
        for (std::size_t i = 0; i < L; ++i)
            if ((w[i] == 'a') != (i + 1 < L && w[i + 1] == 'b')) return false;
        return true;
    }
    if (t == "AltResponse") {  // after each a: a b before the next a
        for (std::size_t i = 0; i < L; ++i)
            if (w[i] == 'a') {
                std::size_t j = i + 1;
                while (j < L && w[j] != 'b' && w[j] != 'a') ++j;
                if (j == L || w[j] == 'a') return false;
            }
        return true;
    }
    if (t == "Choice") return has('a') || has('b');
    if (t == "ExclChoice") return has('a') != has('b');
    if (t == "NotCoExistence") return !(has('a') && has('b'));
    if (t == "NotSuccession") {
        for (std::size_t i = 0; i < L; ++i)
            if (w[i] == 'a' && w.find('b', i + 1) != std::string::npos) return false;
        return true;
    }
    return false;
}

/// Whether the graph accepts the word (one letter per character, by label).
static bool accepts(const spec::declare::Graph& g, const std::string& w) {
    if (g.empty()) return false;
    std::size_t q = g.initial;
    for (char c : w) {
        const std::string label = c == 'a' ? "τ⟨call:S.a⟩" : c == 'b' ? "τ⟨call:S.b⟩" : "τ";
        std::optional<std::size_t> next;
        for (const auto& [l, d] : g.edges[q])
            if (g.letters[l].label == label) next = d;
        if (!next) return false;
        q = *next;
    }
    return g.accepting[q];
}

static void test_declare_against_definitions() {
    const std::vector<std::pair<std::string, std::string>> clauses = {
        {"Init", "Init(call S.a)"}, {"End", "End(call S.a)"}, {"Existence", "Existence(call S.a)"},
        {"Absence", "Absence(call S.a)"}, {"Precedence", "Precedence(call S.a, call S.b)"},
        {"ChainPrecedence", "ChainPrecedence(call S.a, call S.b)"}, {"Response", "Response(call S.a, call S.b)"},
        {"ChainResponse", "ChainResponse(call S.a, call S.b)"}, {"RespExistence", "RespExistence(call S.a, call S.b)"},
        {"CoExistence", "CoExistence(call S.a, call S.b)"}, {"Succession", "Succession(call S.a, call S.b)"},
        {"ChainSuccession", "ChainSuccession(call S.a, call S.b)"}, {"AltResponse", "AltResponse(call S.a, call S.b)"},
        {"Choice", "Choice(call S.a, call S.b)"}, {"ExclChoice", "ExclChoice(call S.a, call S.b)"},
        {"NotCoExistence", "NotCoExistence(call S.a, call S.b)"}, {"NotSuccession", "NotSuccession(call S.a, call S.b)"},
        {"Existence2", "Existence(call S.a, 2)"}, {"Absence3", "Absence(call S.a, 3)"}, {"Exactly2", "Exactly(call S.a, 2)"}};
    // every word over {a, b, o} of length ≤ 6
    std::vector<std::string> words{""};
    for (std::size_t len = 1, from = 0; len <= 6; ++len) {
        const std::size_t to = words.size();
        for (std::size_t i = from; i < to; ++i)
            for (char c : std::string("abo")) words.push_back(words[i] + c);
        from = to;
    }
    for (const auto& [name, text] : clauses) {
        const auto sp = spec::parse("architecture X; property p : " + text + ";");
        spec::declare::Env env;
        const auto x = spec::declare::expand(sp.properties[0].formula, env);
        auto al = spec::declare::alphabet(x, env);
        if (al.activities.size() == 1) al.activities.push_back(spec::parse("architecture X; property p : <call S.b> tt;").properties[0].formula.actions[0]);
        const auto g = spec::declare::build(x, env, al, spec::declare::representative_letters(al));
        std::string tmpl = name;
        std::size_t n = 1;
        if (std::isdigit(static_cast<unsigned char>(tmpl.back()))) {
            n = static_cast<std::size_t>(tmpl.back() - '0');
            tmpl.pop_back();
        }
        std::size_t wrong = 0;
        for (const auto& w : words)
            if (accepts(g, w) != declare_holds(tmpl, w, n)) {
                if (wrong++ < 3) std::cerr << "  " << text << " on \"" << w << "\": graph " << accepts(g, w) << "\n";
            }
        if (wrong) std::cerr << text << ": " << wrong << " word(s) differ\n";
        CHECK(wrong == 0);
    }
}

static void test_generation() {
    // traces of a model: accepted by its graph, of the lengths asked, with the data of their conditions
    const auto sp = spec::parse(R"(architecture X;
property m : Response(call S.a, call S.b where { S.b.x in [1, 3] }) and Precedence(call S.a, call S.b) and Existence(call S.a);
generate m traces 8 length [2, 5];
)");
    spec::declare::Env env;
    const auto x = spec::declare::expand(sp.properties[0].formula, env);
    const auto al = spec::declare::alphabet(x, env);
    CHECK(al.conditions.size() == 1 && al.attached[0] == std::vector<std::size_t>{al.activity(sp.properties[0].formula.kids[0].args[1].action)});
    const auto g = spec::declare::build(x, env, al, spec::declare::representative_letters(al));
    CHECK(!g.empty() && g.pruned == 0);
    const auto ts = spec::declare::traces(g, 8, 2, 5);
    CHECK(ts.size() == 8);
    for (const auto& t : ts) {
        CHECK(t.size() >= 2 && t.size() <= 5);
        std::size_t q = g.initial;
        bool ok = true;
        for (std::size_t l : t) {
            std::optional<std::size_t> next;
            for (const auto& [ll, d] : g.edges[q])
                if (ll == l) next = d;
            if (!next) ok = false;
            else q = *next;
            // a b step satisfying the response carries x in [1, 3] (when it is the target)
        }
        CHECK(ok && g.accepting[q]);
    }
    const auto r = spec::run(sp);
    CHECK(r.generated.size() == 1 && r.generated[0].traces.size() == 8 && r.generated[0].error.empty());
    bool data = false;
    for (const auto& t : r.generated[0].traces) data = data || t.find("S.b.x=") != std::string::npos;
    CHECK(data);
    // unsatisfiable: nothing to generate
    const auto u = spec::run(spec::parse("architecture X; property m : Init(call S.a) and Absence(call S.a); generate m traces 3 length [0, 4];"));
    CHECK(u.generated[0].states == 0);
    // a formula with data at the start: a first configuration step
    const auto st = spec::run(spec::parse(R"(architecture X;
equations e { mu Done = { L.x == 2 } or (<-> tt and [-] Done); }
generate Done traces 3 length [1, 3];)"));
    CHECK(st.generated[0].error.empty() && !st.generated[0].traces.empty());
    CHECK(st.generated[0].traces[0].rfind("@start{L.x=2}", 0) == 0);
}

static void test_ecs() {
    const auto r = spec::run(spec::parse(read("ecs_shooter.orch")));
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified);
    CHECK(r.intents.size() == 2 && r.intents[0].outputs == (std::vector<std::string>{"20", "30"}));
    CHECK(r.generated.size() == 3 && r.generated[0].states > 0 && !r.generated[0].traces.empty());
    // the check-then-act race: the enemy's shot lands between the check and the damage
    const auto race = spec::run(spec::parse(read("ecs_shooter.orch") + "property race : always [call Damage.apply] { World.shot_team == 1 };\n"));
    CHECK(!race.certified && !race.properties.back().holds);
    // (with polyadic steps: the enemy's write of the faction together with the call of the damage)
    const auto& rd = race.properties.back().detail;
    const auto then = rd.rfind("then ");
    CHECK(then != std::string::npos && rd.find("{World.shot_team:=2}", then) != std::string::npos &&
          rd.find("call:Damage.apply", then) != std::string::npos);
    // Declare too strict: the inclusion of Apply Damage is conditional
    const auto strict = spec::run(spec::parse(read("ecs_shooter.orch") + "property strict : Response(call Collision.resolve, call Damage.apply);\n"));
    CHECK(!strict.properties.back().holds && strict.properties.back().detail.find("a run ends with") != std::string::npos);
}

static void test_equations_and_declare_on_runs() {
    const std::string shop = read("shop.orch");
    const auto r = spec::run(spec::parse(shop + R"(
property resp : Response(call Till.checkout, call Warehouse.take where { Warehouse.take.amount in [1, 3] });
property six : Existence(call Warehouse.take, 6);
property seven : Existence(call Warehouse.take, 7);
property big : Absence(call Warehouse.take where { Warehouse.take.amount > 2 });
equations stock {
  nu Inv = { Back.stock in [0, 100] } and [-] Inv;
  mu Sold = { Back.sold == 14 } or (<-> tt and [-] Sold);
  nu Both = Inv and Sold;
}
property inv : Inv;
property both : Both;
property mixed : always [call Warehouse.take] (Sold and Response(call Warehouse.take, return Till.checkout));
)"));
    std::map<std::string, const spec::PropertyResult*> p;
    for (const auto& x : r.properties) p[x.name] = &x;
    CHECK(p.at("resp")->holds && p.at("six")->holds && p.at("inv")->holds && p.at("both")->holds && p.at("mixed")->holds);
    CHECK(!p.at("seven")->holds && p.at("seven")->detail.find("a run ends with") != std::string::npos);
    CHECK(!p.at("big")->holds && p.at("big")->detail.find("{Warehouse.take.amount:=3}") != std::string::npos);
    // errors
    const auto dup = spec::run(spec::parse("architecture X; equations e { mu A = tt; nu A = ff; }"));
    CHECK(!dup.errors.empty() && dup.errors[0].find("two equations") != std::string::npos);
    const auto unknown = spec::run(spec::parse(shop + "property u : Nope;\n"));
    CHECK(!unknown.properties.back().holds && unknown.properties.back().detail.find("unknown variable Nope") != std::string::npos);
    // parse errors
    CHECK(parse_fails_at("architecture X;\nproperty p : Respond(call S.a, call S.b);", 2));
    CHECK(parse_fails_at("architecture X;\nproperty p : Response(call S.a);", 2));
    CHECK(parse_fails_at("architecture X;\nproperty p : Response(call S.a, call S.b, 2);", 2));
    CHECK(parse_fails_at("architecture X;\nequations e { min X = tt; }", 2));
    CHECK(parse_fails_at("architecture X;\ngenerate m traces 2 length [5, 1];", 2));
}

static void test_tbox() {
    const std::string ecs = read("ecs_shooter.orch");
    const auto r = spec::tbox::reason(spec::parse(ecs));
    CHECK(r.present && r.errors.empty() && r.consistent && r.unsatisfiable.empty());
    CHECK(r.axioms == 23 && r.implicit == 32);
    CHECK(r.entailments.size() == 2 && r.entailments[0].second && r.entailments[1].second);
    CHECK(r.models.size() == 2);
    // the witness of a projectile: one entity and its five components, with distinct identifiers (keys)
    const std::string& w = r.models[0].second;
    for (const char* c : {"\"Position\"", "\"Velocity\"", "\"Sprite\"", "\"Projectile\"", "\"Faction\""}) CHECK(w.find(c) != std::string::npos);
    std::set<std::string> ids;
    for (std::size_t at = w.find("\"Id\" a STRING #"); at != std::string::npos; at = w.find("\"Id\" a STRING #", at + 1))
        ids.insert(w.substr(at, 18));
    CHECK(ids.size() >= 5);  // the components' identifiers are distinct (the entity's may equal one: another key)
    CHECK(r.models[1].second.find("\"Tag\" \"ship\"") != std::string::npos);

    auto with = [&](const std::string& extra) {
        std::string t = ecs;
        const auto at = t.find("  witness \"ProjectileEntity\";");
        return spec::tbox::reason(spec::parse(t.insert(at, extra)));
    };
    // an unsatisfiable concept; an inconsistent TBox; an entailment that fails
    CHECK(with("  \"Bad\" equiv \"Entity\" and \"Component\";\n").unsatisfiable == std::vector<std::string>{"Bad"});
    CHECK(!with("  top sub \"Entity\" and \"Component\";\n").consistent);
    const auto no = with("  entails \"Entity\" sub some \"Components\" . \"Component\";\n");
    CHECK(no.entailments.size() == 3 && !no.entailments[2].second);
    // role axioms
    const auto roles = with(
        "  entails some \"Manages\" . some \"Children\" . \"Entity\" sub some \"Manages\" . \"Entity\";\n"
        "  entails \"Component\" sub atmost 1 inverse \"Components\";\n"
        "  entails some \"Children\" . top sub not some \"Properties\" . \"Entity\" or top;\n");
    CHECK(roles.entailments.size() == 5 && roles.entailments[2].second && roles.entailments[3].second && roles.entailments[4].second);
    // keys: two properties of one entity with the same key are one property
    const auto keys = with("  entails \"Entity\" and atleast 2 \"Properties\" sub not some \"Properties\" . some \"Key\" . {\"k\"} or atmost 1 \"Properties\" . some \"Key\" . {\"k\"};\n");
    CHECK(keys.entailments.back().second);
    // a data role used as an object role
    CHECK(!with("  \"Entity\" sub some \"Id\" . \"Entity\";\n").errors.empty());
    // a bound too small for the witness
    std::string small = ecs;
    small.replace(small.find("tbox bound 6"), 12, "tbox bound 3");
    const auto s3 = spec::tbox::reason(spec::parse(small));
    CHECK(s3.models[0].second.find("none with at most 3") != std::string::npos);
    // the whole specification: certified with its TBox; not with an inconsistent one
    std::string bad = ecs;
    bad.insert(bad.find("  witness \"ProjectileEntity\";"), "  top sub bottom;\n");
    const auto rb = spec::run(spec::parse(bad));
    CHECK(!rb.certified && std::find(rb.errors.begin(), rb.errors.end(), "TBox: no finite model") != rb.errors.end());
    // parse errors
    CHECK(parse_fails_at("architecture X;\ntbox { \"A\" sub some \"r\" \"B\"; }", 2));
    CHECK(parse_fails_at("architecture X;\ntbox bound 0 { }", 2));
}

static spec::Cond cond_of(const std::string& text) {
    return spec::parse("architecture X; property p : { " + text + " };").properties[0].formula.data;
}

/// The polyhedra: the Galois connection with the conditions, and the transformers.
static void test_polyhedra() {
    using namespace spec::poly;
    auto one = [](const std::string& c) { return (*pieces(cond_of(c)))[0]; };
    CHECK(one("x >= 1 && x <= 3").point()->at("x") == Q(mdf::BigInt(1)));
    CHECK(one("x > 1 && x < 2 && y == x + 1").point().has_value());
    CHECK(pieces(cond_of("x > 1 && x < 1"))->empty());
    CHECK(pieces(cond_of("x != 2"))->size() == 2);
    CHECK(pieces(cond_of("!(x in [0, 10))"))->size() == 2);
    CHECK(!pieces(cond_of("x * y > 2")).has_value());           // not linear
    CHECK(one("x <= 3 && x >= 3").key() == one("x == 3").key());  // canonical
    CHECK(one("x <= 3 && x <= 5 && x <= 4").key() == one("x <= 3").key());  // redundancy removed
    // ∃: the projection of x - y == 1 && x in [0, 2] on y is y in [-1, 1]
    const auto p = one("x - y == 1 && x in [0, 2]").forget({"x"});
    CHECK(p.key() == one("y in [-1, 1]").key());
    CHECK(one("x in [0, 5]").includes(one("x in [1, 2]")) && !one("x in [1, 2]").includes(one("x in [0, 5]")));
    // every point of every piece satisfies the condition (γ∘α is exact on these)
    for (const char* c : {"x != 2 && x in [0, 4]", "!(x - y in [1, 3]) && y > 0", "x + 2 * y == 7 || x < -3", "!(x <= y && y <= 2 * x)"}) {
        for (const bool truth : {true, false}) {
            const auto ps = pieces(cond_of(c), truth);
            for (const auto& piece : *ps) {
                const auto pt = piece.point();
                CHECK(pt.has_value());
                std::map<std::string, double> v;
                for (const auto& [k, q] : *pt) v[k] = q.to_double();
                if (!v.contains("x")) v["x"] = 0;
                if (!v.contains("y")) v["y"] = 0;
                CHECK(spec::declare::holds(cond_of(c), v) == truth);
            }
        }
    }
    // the adjunction of the transformers: post(P) meets Q iff P meets pre(Q), for every P, Q, step
    const std::vector<std::string> cs = {"x in [0, 3]", "x - y >= 2", "y in [1, 4] && x <= y", "x + y == 5", "x > 10", "y < 0"};
    int checked = 0;
    for (const auto& a : cs)
        for (const auto& b : cs)
            for (const auto& c : cs)
                for (const std::set<std::string>& w : {std::set<std::string>{"x"}, std::set<std::string>{"y"}, std::set<std::string>{"x", "y"}}) {
                    const auto P = one(a), Qp = one(b), C = one(c);
                    CHECK(post(P, w, C).meet(Qp).empty() == P.meet(pre(Qp, w, C)).empty());
                    ++checked;
                }
    CHECK(checked == 6 * 6 * 6 * 3);
}

/// Correlations in generated traces: the data of every step satisfies its conditions, along the trace.
static void test_correlations() {
    const auto sp = spec::parse(R"(architecture C;
property m : Response(call A.f where { A.f.x in [1, 5] }, call B.g where { B.g.y == A.f.x + 1 })
             and Precedence(call A.f, call B.g) and Existence(call B.g where { B.g.y >= 3 });
)");
    spec::declare::Env env;
    const auto x = spec::declare::expand(sp.properties[0].formula, env);
    const auto al = spec::declare::alphabet(x, env);
    const auto g = spec::declare::build(x, env, al, spec::declare::representative_letters(al));
    const auto ts = spec::declare::traces(g, 40, 2, 5);
    CHECK(ts.size() == 40);
    std::size_t correlated = 0;
    for (const auto& t : ts) {
        const auto values = spec::declare::witness(g, t);
        std::map<std::string, double> store;
        for (std::size_t i = 0; i < t.size(); ++i) {
            for (const auto& [k, v] : values[i]) store[k] = v;
            const auto& l = g.letters[t[i]];
            for (std::size_t c = 0; c < al.conditions.size(); ++c) {
                bool relevant = false;
                for (std::size_t act : al.attached[c]) relevant = relevant || act == SIZE_MAX || l.matched[act];
                if (!relevant) continue;
                if (spec::declare::holds(al.conditions[c], store) != static_cast<bool>(l.valuation[c])) {
                    std::cerr << "  step " << i << " " << l.to_string(values[i]) << ": " << spec::to_string(al.conditions[c]) << "\n";
                    CHECK(false);
                }
            }
            if (l.label.find("B.g") != std::string::npos && store.contains("A.f.x") && store["B.g.y"] == store["A.f.x"] + 1) ++correlated;
        }
        for (const auto& v : values)
            for (const auto& [k, q] : v) CHECK(q == static_cast<double>(static_cast<long>(q)));  // integers, here
    }
    CHECK(correlated > 0);
}

/// Poly-DECLARE: polyadic steps, in the specification graph and in the runs.
static void test_polyadic() {
    // a precedence is not released by a target together with the activation
    auto graph = [](const std::string& clause, bool polyadic) {
        const auto sp = spec::parse("architecture X; property p : " + clause + ";");
        spec::declare::Env env;
        env.polyadic = polyadic;
        const auto x = spec::declare::expand(sp.properties[0].formula, env);
        const auto al = spec::declare::alphabet(x, env);
        return spec::declare::build(x, env, al, spec::declare::representative_letters(al, true));
    };
    auto accepts_pair = [](const spec::declare::Graph& g) {
        for (const auto& [l, d] : g.edges[g.initial])
            if (g.letters[l].label.find(spec::constituent_separator()) != std::string::npos) return g.accepting[d] != 0;
        return false;
    };
    CHECK(!accepts_pair(graph("Precedence(call S.a, call S.b)", true)));
    CHECK(accepts_pair(graph("Precedence(call S.a, call S.b)", false)));
    CHECK(!accepts_pair(graph("Succession(call S.a, call S.b)", true)));
    CHECK(accepts_pair(graph("Response(call S.a, call S.b)", true)));  // the target together with its activation
    // a pair whose constituents write the same variable is no step
    {
        const auto sp = spec::parse("architecture X; property p : Response(call S.a where { S.a.x > 0 }, call S.a where { S.a.x < 0 }) and Existence(call T.b where { T.b.y > 0 });");
        spec::declare::Env env;
        const auto x = spec::declare::expand(sp.properties[0].formula, env);
        const auto al = spec::declare::alphabet(x, env);
        bool pair_with_t = false;
        for (const auto& l : spec::declare::representative_letters(al, true))
            if (l.label.find(spec::constituent_separator()) != std::string::npos) pair_with_t = pair_with_t || l.label.find("T.b") != std::string::npos;
        CHECK(pair_with_t);
    }
    // the runs of the shooter: what happens together, and the competing calls
    const auto r = spec::run(spec::parse(read("ecs_shooter.orch")));
    CHECK(r.concurrency.polyadic && r.concurrency.steps > 0);
    const auto& t = r.concurrency.together;
    CHECK(std::find(t.begin(), t.end(), "Damage.apply ‖ Projectiles.fire") != t.end());
    CHECK(std::find(t.begin(), t.end(), "Movement.move ‖ Render.render") == t.end());
    bool competing = false;
    for (const auto& x : r.concurrency.races) competing = competing || x.find("competing calls of Projectiles.fire") != std::string::npos;
    CHECK(competing);
    // interleaving only: no polyadic step
    std::string inter = read("ecs_shooter.orch");
    inter.replace(inter.find("concurrency polyadic;"), 21, "concurrency interleaving;");
    const auto ri = spec::run(spec::parse(inter));
    CHECK(!ri.concurrency.polyadic && ri.concurrency.steps == 0);
    bool together_fails = false;
    for (const auto& p : ri.properties) together_fails = together_fails || (p.name == "fire_during_damage" && !p.holds);
    CHECK(together_fails);
}

// item 4: code generation -- the ECS shooter with its systems' APIs only (and no game loop nor enemy AI):
// the generated While code deploys and verifies, with the hand-written game's answers
static void test_synthesis() {
    using spec::gen::Decision;
    using spec::gen::Failure;
    const std::string src = read("ecs_generated.orch");
    const spec::Specification in = spec::parse(src);
    CHECK(spec::gen::needs_synthesis(in));
    const auto r = spec::run(in);
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified && r.synthesis && r.synthesis->ok());
    CHECK(r.intents.size() == 2 && r.intents[0].outputs == (std::vector<std::string>{"20", "30"}) &&
          r.intents[1].outputs == (std::vector<std::string>{"3", "4"}));
    const auto& syn = *r.synthesis;
    CHECK(syn.generated.size() == 8);  // six bodies, two functions created with their APIs
    auto fn = [&](const std::string& sv, const std::string& f) -> const spec::FunctionDecl* {
        for (const auto& s : syn.spec.services)
            if (s.name == sv)
                for (const auto& g : s.functions)
                    if (g.name == f) return &g;
        return nullptr;
    };
    auto named = [&](const spec::gen::FunctionRef& x, const std::string& n) {
        return x.owner(syn.spec).name + "." + x.in(syn.spec).name == n;
    };
    // the API of the game loop: from the intent and the inclusions; its precondition from Movement.move's
    const auto* tick = fn("Game", "tick");
    CHECK(tick && tick->params.size() == 1 && tick->result_type && tick->contract.size() == 1);
    CHECK(std::any_of(syn.decisions.begin(), syn.decisions.end(), [&](const Decision& d) {
        return d.kind == Decision::Kind::precondition && named(d.in, "Game.tick") && d.callee && named(*d.callee, "Movement.move");
    }));
    // the order of the calls (Precedence) and the data passed (the polyhedron of the where clauses)
    if (tick) {
        std::vector<std::string> order;
        for (const auto& st : tick->body)
            if (st.invocation) order.push_back(st.invocation->service + "." + st.invocation->function);
        CHECK(order == (std::vector<std::string>{"Movement.move", "Projectiles.fire", "Collision.resolve", "Render.render"}));
        CHECK(tick->body[1].invocation->args.size() == 1 && tick->body[1].invocation->args[0].kind == spec::Expr::Kind::number);
        CHECK(tick->body[3].invocation->args[0].kind == spec::Expr::Kind::target && tick->body[0].target &&
              tick->body[3].invocation->args[0].target.name == tick->body[0].target->name);  // the moved x is drawn
    }
    // Apply Damage only on a hit: the guard on the caller's ghosts (atomic capture), not on the racy state
    const auto* resolve = fn("Collision", "resolve");
    CHECK(resolve && resolve->body.size() >= 3 && resolve->body[0].kind == spec::Statement::Kind::atomic &&
          resolve->body[1].kind == spec::Statement::Kind::ite && resolve->body[1].body.size() == 1 &&
          resolve->body[1].body[0].invocation && resolve->body[1].body[0].invocation->function == "apply");
    CHECK(std::any_of(syn.decisions.begin(), syn.decisions.end(), [&](const Decision& d) {
        return d.kind == Decision::Kind::guard && named(d.in, "Collision.resolve") && d.guard && d.from && !d.from->empty();
    }));
    // the effects: one atomic read-modify-write each (no lost update between two shots)
    const auto* fire = fn("Projectiles", "fire");
    CHECK(fire && fire->body.size() == 3 && fire->body[1].kind == spec::Statement::Kind::atomic &&
          fire->body[2].kind == spec::Statement::Kind::ret);

    // the printed code is the language's: put back in the source, it parses, deploys and verifies as is
    std::vector<std::pair<std::pair<std::size_t, std::size_t>, std::string>> edits;
    for (const auto& sv : in.services) {
        const auto& out = *std::find_if(syn.spec.services.begin(), syn.spec.services.end(), [&](const auto& x) { return x.name == sv.name; });
        bool touched = sv.functions.size() != out.functions.size();
        for (const auto& f : sv.functions) touched = touched || !f.has_body;
        if (!touched) continue;
        const auto from = src.find("service " + sv.name + " at");
        edits.push_back({{from, sv.close + 1}, spec::gen::print(out)});
    }
    std::sort(edits.begin(), edits.end(), [](const auto& a, const auto& b) { return a.first.first > b.first.first; });
    std::string back = src;
    for (const auto& [range, text] : edits) back.replace(range.first, range.second - range.first, text);
    const spec::Specification again = spec::parse(back);
    CHECK(!spec::gen::needs_synthesis(again));
    const auto r2 = spec::run(again);
    if (!r2.certified) std::cerr << r2.to_string();
    CHECK(r2.certified && !r2.synthesis && r2.intents[0].outputs == r.intents[0].outputs);

    // failures, as constructs: a fixed API whose parameter nothing determines; contradictory data
    // (the game loop's API not fixed: dx becomes its input; fixed: the generation stops)
    const std::string loose = replace(src, "{ Movement.move.dx == Game.tick.input }", "{ Game.tick.input >= 0 }");
    const auto open = spec::gen::synthesise(spec::parse(loose));
    CHECK(open.ok() && std::any_of(open.decisions.begin(), open.decisions.end(), [](const Decision& d) {
        return d.kind == Decision::Kind::input && d.target && d.target->name == "dx";
    }));
    const auto fixed = spec::gen::synthesise(spec::parse(replace(loose, "service Game at Loop ontology \"Gameplay\" { }",
                                                                 "service Game at Loop ontology \"Gameplay\" { function tick(input : INTEGER) -> INTEGER; }")));
    CHECK(std::any_of(fixed.failures.begin(), fixed.failures.end(), [&](const Failure& f) {
        return f.kind == Failure::Kind::fixed_api && f.target && f.target->name == "dx";
    }));
    const auto unsat = spec::gen::synthesise(spec::parse(replace(src, "{ Projectiles.fire.team == 2 }", "{ Projectiles.fire.team == 2 && Projectiles.fire.team == 3 }")));
    CHECK(std::any_of(unsat.failures.begin(), unsat.failures.end(), [&](const Failure& f) { return f.kind == Failure::Kind::unsatisfiable; }));
    CHECK(!spec::run(spec::parse(replace(src, "{ Projectiles.fire.team == 2 }", "{ Projectiles.fire.team == 2 && Projectiles.fire.team == 3 }"))).errors.empty());
}

// item 5: the control test.  The hand-written ECS shooter (R, ecs_shooter.orch) against
//   (D) ecs_declarative.orch: the TBox and the rules only -- no ontology, location or service;
//   (S) ecs_placed.orch: the ontologies and the services' names, the rules over unplaced activities;
// and a negative control: S with opaque activity names (nothing for the alignment to go by).
struct Comparison {
    double placement = 0;          // R's functions found in the same service
    double calls = 0;              // Jaccard of the call graphs (caller function -> callee function)
    double api = 0;                // R's functions with as many parameters and a result iff R's has one
    bool answers = false;          // the users' answers are R's
    bool tbox = false;             // consistent, the entailments hold
    double steps = 0;              // the players' worst measured run, over R's
    std::string to_string() const {
        char b[200];
        std::snprintf(b, sizeof b, "placement %.2f, call graph %.2f, APIs %.2f, answers %s, TBox %s, steps x%.2f", placement, calls, api,
                      answers ? "same" : "differ", tbox ? "ok" : "NOT ok", steps);
        return b;
    }
};
static std::set<std::string> call_graph(const spec::Report& r) {
    std::set<std::string> out;
    for (const auto& a : r.alignments) {
        const auto colon = a.find(": ");
        if (colon == std::string::npos) continue;
        std::string rest = a.substr(colon + 2);
        std::size_t at = 0;
        while (at < rest.size()) {
            auto comma = rest.find(", ", at);
            if (comma == std::string::npos) comma = rest.size();
            std::string e = rest.substr(at, comma - at);
            e.erase(std::remove(e.begin(), e.end(), ' '), e.end());
            out.insert(e);
            at = comma + 2;
        }
    }
    return out;
}
static Comparison compare_with(const spec::Report& R, const spec::Specification& RS, const spec::Report& X, const spec::Specification& XS) {
    Comparison c;
    auto functions = [](const spec::Specification& s) {
        std::map<std::string, const spec::FunctionDecl*> out;
        for (const auto& sv : s.services)
            for (const auto& f : sv.functions) out[sv.name + "." + f.name] = &f;
        return out;
    };
    const auto fr = functions(RS), fx = functions(XS);
    std::size_t same = 0, api = 0;
    for (const auto& [n, f] : fr)
        if (fx.contains(n)) {
            ++same;
            const auto* g = fx.at(n);
            if (g->params.size() == f->params.size() && g->result_type.has_value() == f->result_type.has_value()) ++api;
        }
    c.placement = fr.empty() ? 0 : double(same) / double(fr.size());
    c.api = fr.empty() ? 0 : double(api) / double(fr.size());
    const auto gr = call_graph(R), gx = call_graph(X);
    std::size_t both = 0;
    for (const auto& e : gr) both += gx.contains(e);
    c.calls = gr.empty() && gx.empty() ? 1 : double(both) / double(gr.size() + gx.size() - both);
    c.answers = R.intents.size() == X.intents.size();
    for (std::size_t i = 0; c.answers && i < R.intents.size(); ++i) c.answers = R.intents[i].outputs == X.intents[i].outputs;
    c.tbox = X.tbox.present && X.tbox.consistent && std::all_of(X.tbox.entailments.begin(), X.tbox.entailments.end(), [](const auto& e) { return e.second; });
    std::size_t rs = 0, xs = 0;
    for (const auto& i : R.intents) rs = std::max(rs, i.measured_max);
    for (const auto& i : X.intents) xs = std::max(xs, i.measured_max);
    c.steps = rs ? double(xs) / double(rs) : 0;
    return c;
}
/// The house scene: R (house_scene.orch), D (house_declarative.orch) and S (house_placed.orch) --
/// stairs, walls, doors as ECS entities, every change checked at the boundaries
static void test_house() {
    const spec::Specification RS = spec::parse(read("house_scene.orch"));
    const auto R = spec::run(RS);
    if (!R.certified) std::cerr << R.to_string();
    CHECK(R.certified);
    // the checks reject: floors 2 and 3 cannot be joined (the house has 3), the stairs then move alone
    for (const auto& ic : R.intents) {
        if (ic.intent == "designer") CHECK(ic.outputs == std::vector<std::string>{"35"});
        if (ic.intent == "outside") CHECK((ic.outputs == std::vector<std::string>{"50", "60"}));
    }
    const auto D = spec::run(spec::parse(read("house_declarative.orch")));
    if (!D.certified) std::cerr << D.to_string();
    CHECK(D.certified && D.synthesis && !D.placement);
    if (D.synthesis) {
        const auto cd = compare_with(R, RS, D, D.synthesis->spec);
        std::cout << "  house (D) declarative:    " << cd.to_string() << "\n";
        CHECK(cd.placement == 1 && cd.api == 1 && cd.calls >= 0.8 && cd.answers && cd.tbox);
    }
    const auto S = spec::run(spec::parse(read("house_placed.orch")));
    if (!S.certified) std::cerr << S.to_string();
    CHECK(S.certified && S.placement && S.placement->ok() && S.synthesis);
    if (S.synthesis) {
        const auto cs = compare_with(R, RS, S, S.synthesis->spec);
        std::cout << "  house (S) placed:         " << cs.to_string() << "\n";
        CHECK(cs.placement == 1 && cs.api == 1 && cs.calls >= 0.8 && cs.answers && cs.tbox);
    }
}

static void test_control() {
    const spec::Specification RS = spec::parse(read("ecs_shooter.orch"));
    const auto R = spec::run(RS);
    CHECK(R.certified);
    // (D): everything derived from the rules
    const auto D = spec::run(spec::parse(read("ecs_declarative.orch")));
    if (!D.certified) std::cerr << D.to_string();
    CHECK(D.certified && D.synthesis && !D.placement);
    if (D.synthesis) {
        const auto cd = compare_with(R, RS, D, D.synthesis->spec);
        std::cout << "  control (D) declarative:  " << cd.to_string() << "\n";
        CHECK(cd.placement == 1 && cd.api == 1 && cd.calls >= 0.8 && cd.answers && cd.tbox);
        // the locations, from the rules' conditions: R's variables, initial values and invariants
        const auto& L = D.synthesis->spec.locations;
        const auto w = std::find_if(L.begin(), L.end(), [](const spec::Location& l) { return l.name == "World"; });
        CHECK(w != L.end() && w->variables.size() == 7);
        for (const auto& rl : RS.locations)
            for (const auto& rv : rl.variables)
                for (const auto& dl : L)
                    if (dl.name == rl.name)
                        for (const auto& dv : dl.variables)
                            if (dv.name == rv.name) CHECK(dv.init == rv.init && dv.range.has_value() == rv.range.has_value());
    }
    // (S): the activities placed by alignment, then the code generated
    const std::string placed_src = read("ecs_placed.orch");
    const spec::Specification SS = spec::parse(placed_src);
    CHECK(spec::place::needs_placement(SS) && !spec::place::needs_placement(RS) && !spec::place::needs_placement(spec::parse(read("ecs_declarative.orch"))));
    const auto S = spec::run(SS);
    if (!S.certified) std::cerr << S.to_string();
    CHECK(S.certified && S.placement && S.placement->ok() && S.synthesis);
    if (S.placement && S.synthesis) {
        const auto cs = compare_with(R, RS, S, S.synthesis->spec);
        std::cout << "  control (S) placed:       " << cs.to_string() << "\n";
        CHECK(cs.placement == 1 && cs.api == 1 && cs.calls >= 0.8 && cs.answers && cs.tbox);
        // the location filters: render_frame can only be at Screen, the World activities only at World
        const auto& P = *S.placement;
        for (std::size_t i = 0; i < P.activities.size(); ++i)
            if (P.activities[i].name == "render_frame") CHECK(P.candidates[i].size() == 1);
        // resolve_hit does not align by name with Collision: minimal refactoring (no dead service) places it
        for (std::size_t i = 0; i < P.activities.size(); ++i)
            if (P.activities[i].name == "resolve_hit") CHECK(P.candidates[i].front().service != P.ranked.front().service[i]);
    }
    // negative control: opaque activity names -- the alignment has nothing to go by, and the placement,
    // although its code may still satisfy the rules, is not R's
    std::string opaque = placed_src;
    const std::vector<std::string> acts = {"tick_game", "attack_by_enemy", "move_character", "fire_projectile", "spawn_entity", "resolve_hit", "apply_damage", "render_frame"};
    for (std::size_t i = 0; i < acts.size(); ++i) {
        std::size_t at;
        while ((at = opaque.find(acts[i])) != std::string::npos) opaque.replace(at, acts[i].size(), "step" + std::string(1, char('q' + i)) + "x");
    }
    const auto N = spec::run(spec::parse(opaque));
    CHECK(N.placement);
    if (N.placement) {
        // (the names differ from R's by construction: the services the activities went to are compared)
        const std::vector<std::string> expected = {"Game", "EnemyAI", "Movement", "Projectiles", "Entities", "Collision", "Damage", "Render"};
        const auto& P = *N.placement;
        std::size_t right = 0;
        if (P.chosen)
            for (std::size_t i = 0; i < P.activities.size(); ++i) {
                const std::size_t k = std::stoul(std::to_string(P.activities[i].name[4] - 'q'));
                const auto& sv = P.spec.services[P.attempts[*P.chosen].assignment.service[i]].name;
                right += sv == expected.at(k);
            }
        const double acc = double(right) / double(expected.size());
        std::cout << "  control (N) opaque names: " << right << " of 8 activities in R's service"
                  << (N.certified ? ", certified" : ", not certified") << " after " << P.attempts.size() << " placement(s)\n";
        CHECK(acc < 0.9 || !N.certified);
    }
}

// @inject "file": the file's content in place of the directive; circular injections are errors
static void test_inject() {
    namespace fs = std::filesystem;
    const fs::path dir = fs::temp_directory_path() / "formallogic_inject";
    fs::remove_all(dir);
    fs::create_directories(dir / "parts");
    auto write = [&](const fs::path& p, const std::string& t) { std::ofstream(p) << t; };
    const std::string ecs = read("ecs_shooter.orch");
    // the ontologies and the locations in files of their own, injected (one from a subfolder)
    const auto o1 = ecs.find("ontology \"Components\""), o2 = ecs.find("// ---------------------------------------------------------------- the structure");
    const auto l1 = ecs.find("// the component storage"), l2 = ecs.find("// «Manager»");
    write(dir / "parts" / "ontologies.orch", ecs.substr(o1, o2 - o1));
    write(dir / "locations.orch", "// the locations\n@inject \"parts/empty.orch\";\n" + ecs.substr(l1, l2 - l1));
    write(dir / "parts" / "empty.orch", "// nothing\n");
    std::string main = ecs;
    main.replace(l1, l2 - l1, "@inject \"locations.orch\"\n");
    main.replace(o1, o2 - o1, "@inject \"parts/ontologies.orch\";\n");
    write(dir / "main.orch", main);
    const spec::Source src = spec::expand_file((dir / "main.orch").string());
    CHECK(src.root.children.size() == 2 && src.root.children[0].written == "parts/ontologies.orch" &&
          src.root.children[1].children.size() == 1 && src.root.children[1].children[0].error.empty());
    const spec::Specification sp = spec::parse(src);
    CHECK(sp.ontologies.size() == 3 && sp.locations.size() == 4 && sp.source);
    // the declarations map back to their files
    for (const auto& d : sp.declarations)
        if (d.kind == "variable" && d.name == "World.enemy_hp") {
            const auto p = src.at(d.begin);
            CHECK(fs::path(p.file).filename() == "locations.orch" && p.line == 7);
        }
    for (const auto& d : sp.declarations)
        if (d.kind == "field" && d.name == "Components/Health.HP") CHECK(fs::path(src.at(d.begin).file).filename() == "ontologies.orch");
    CHECK(spec::run(sp).certified);
    // an error in an injected file: at its line there
    write(dir / "parts" / "empty.orch", "// nothing\nlocation Broken {\n  var x INTEGER;\n}\n");
    try {
        spec::parse(spec::expand_file((dir / "main.orch").string()));
        CHECK(false);
    } catch (const spec::ParseError& e) {
        CHECK(fs::path(e.file).filename() == "empty.orch" && e.line == 3);
    }
    // circular: a -> b -> a, reported at the directive closing the cycle
    write(dir / "a.orch", "architecture A;\n@inject \"b.orch\"\n");
    write(dir / "b.orch", "location L;\n@inject \"a.orch\"\n");
    try {
        spec::expand_file((dir / "a.orch").string());
        CHECK(false);
    } catch (const spec::ParseError& e) {
        CHECK(fs::path(e.file).filename() == "b.orch" && e.line == 2 && std::string(e.what()).find("circular") != std::string::npos);
    }
    // tolerant (the IDE): the cycle and a missing file are in the tree, the rest still expanded
    write(dir / "b.orch", "location L;\n@inject \"a.orch\"\n@inject \"missing.orch\"\n");
    const auto t = spec::expand_file((dir / "a.orch").string(), {}, true);
    CHECK(t.root.children.size() == 1 && t.root.children[0].children.size() == 2 &&
          t.root.children[0].children[0].error.find("circular") == 0 && t.root.children[0].children[1].error.find("cannot read") == 0);
    CHECK(spec::parse(t).locations.size() == 1);
    fs::remove_all(dir);
}

// the IDE's exports: the outline of a file with injections; the specification as deployed -- for a
// declarative one, the one generated -- in the language's syntax, which parses and certifies as is
static void test_ide() {
    const std::string dir = std::string(SPEC_DIR);
    const std::string o = spec::ide::outline(dir + "/ecs_injected/ecs.orch");
    CHECK(o.find("\"diagnostics\":[]") != std::string::npos && o.find("\"written\":\"systems/all.orch\"") != std::string::npos &&
          o.find("\"written\":\"world_systems.orch\"") != std::string::npos);
    // a syntax error in a buffer (unsaved), reported at its file and line
    const std::string bad = spec::ide::outline(dir + "/ecs_injected/ecs.orch", {{dir + "/ecs_injected/world.orch", "location World {\n  var x INTEGER;\n}\n"}});
    CHECK(bad.find("world.orch\",\"line\":2") != std::string::npos);
    for (const char* f : {"ecs_declarative.orch", "ecs_placed.orch"}) {
        const std::string text = spec::ide::deployed_source(dir + "/" + f);
        const spec::Specification d = spec::parse(text);
        CHECK(!spec::gen::needs_synthesis(d) && !spec::place::needs_placement(d));
        const auto r = spec::run(d);
        if (!r.certified) std::cerr << f << ":\n" << text << r.to_string();
        CHECK(r.certified && r.intents.size() == 2 && r.intents[0].outputs == (std::vector<std::string>{"20", "30"}));
    }
    spec::ide::CompileOptions co;
    const std::string c = spec::ide::compile(dir + "/ecs_shooter.orch", {}, co);
    CHECK(c.find("\"certified\":true") != std::string::npos && c.find("\"lts\":{\"initial\"") != std::string::npos &&
          c.find("@startuml") != std::string::npos && c.find("\"pairs\":[") != std::string::npos);
}

// Data types: tagged unions and tuples in the variables, locals, parameters, results and ontology
// fields (records); match, is, projections; and the general inductives of a Christine module.
static void test_plain_english() {
    using namespace spec;
    // the plain forms lower to the formulas and axioms they stand for
    const auto s = spec::parse(
        "architecture P;\n"
        "property a : never call S.f where { S.f.x > 1 };\n"
        "property b : never { L.y < 0 };\n"
        "property c : must_precede(call S.f, call S.g);\n"
        "property d : must_follow(call S.f, call S.g);\n"
        "property e : mutually_exclusive(call S.f, call S.g);\n"
        "property f : must_happen(call S.g);\n"
        "property g : within_steps(2, { L.y == 1 });\n"
        "property h : never call S.g;\n"
        "tbox bound 4 { type T extends U { k: Id [1..1] @key; c: C [2..*] @unique; v: INTEGER; } disjoint type A, B; witness T; }\n");
    const auto& p = s.properties;
    CHECK(p[0].formula.kind == Hml::Kind::always && p[0].formula.kids[0].kind == Hml::Kind::box &&
          p[0].formula.kids[0].kids[0].kind == Hml::Kind::data &&
          p[0].formula.kids[0].kids[0].data.kind == Cond::Kind::negation);
    CHECK(p[0].formula.to_string() == "never call S.f where { S.f.x > 1 }");  // reports show what was written
    CHECK(p[1].formula.kind == Hml::Kind::always && p[1].formula.kids[0].kind == Hml::Kind::data);
    CHECK(p[2].formula.kind == Hml::Kind::declare && p[2].formula.name == "Precedence");
    CHECK(p[3].formula.name == "Response" && p[4].formula.name == "NotCoExistence" && p[5].formula.name == "Existence");
    CHECK(p[6].formula.kind == Hml::Kind::disjunction && p[6].formula.to_string() == "within_steps(2, { L.y == 1 })");
    CHECK(p[7].formula.kids[0].kind == Hml::Kind::box && p[7].formula.kids[0].kids[0].kind == Hml::Kind::ff);
    // T extends U; k: only, exactly 1; c: only, atleast 2, functional inverse; v: only; key T (k); disjoint; witness
    std::map<Axiom::Kind, int> kinds;
    for (const auto& x : s.tbox) ++kinds[x.kind];
    CHECK(kinds[Axiom::Kind::sub] == 6 && kinds[Axiom::Kind::functional] == 1 && kinds[Axiom::Kind::key] == 1 &&
          kinds[Axiom::Kind::disjoint] == 1 && kinds[Axiom::Kind::model] == 1);
    bool exact = false, inv = false;
    for (const auto& x : s.tbox) {
        if (x.kind == Axiom::Kind::sub && x.concepts[1].kind == DLConcept::Kind::exactly) exact = x.concepts[1].n == 1 && x.concepts[1].role.name == "k";
        if (x.kind == Axiom::Kind::functional) inv = x.roles[0].inverse && x.roles[0].name == "c";
    }
    CHECK(exact && inv);
    CHECK(parse_fails_at("architecture P;\nproperty a : within_steps(300, tt);", 2));
    CHECK(parse_fails_at("architecture P;\ntbox { type T { f: C [3..1]; } }", 2));
}

static void test_data_types() {
    const spec::Specification s = spec::parse(read("data_types.orch"));
    CHECK(s.types.size() == 2 && s.types[0].ctors.size() == 3 && s.types[1].tuple.size() == 2);
    CHECK(s.field_datatypes.size() == 2);
    const auto r = spec::run(s);
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified && r.intents.size() == 2 && r.intents[0].outputs == (std::vector<std::string>{"12"}) &&
          r.intents[1].outputs == (std::vector<std::string>{"12"}));
    // a constructor of no declared type: refused where it is written
    const std::string text = read("data_types.orch");
    CHECK(parse_fails_at(replace(text, "s := Shape.empty;", "s := Shape.square;"), 21));
    // arithmetic on a data value: refused where it is written; on a field (a projection), fine
    CHECK(parse_fails_at(replace(text, "a := 3 * r * r;", "a := 3 * s;"), 34));
    CHECK(parse_fails_at(replace(text, "s is Shape.empty", "s is Shape.square"), 38));
    // the general inductives of a Christine module (list) as data types of the services
    const auto l = spec::run(spec::parse(read("christine_lists.orch")));
    if (!l.certified) std::cerr << l.to_string();
    CHECK(l.certified && l.intents.size() == 1 && l.intents[0].outputs == (std::vector<std::string>{"19"}));
}

// The ontology of a service that declares none: inferred from the fields its code reads and writes
// (records.orch without its two ontologies: still aligned field by field, still 7); nothing
// structured, nothing inferred (the declarative house: its TBox only)
static void test_inferred_ontologies() {
    std::string text = read("records.orch");
    text = replace(text, "ontology \"A\" { concept \"Pair\" { \"Left\": INTEGER \"Right\": INTEGER } }\n", "");
    text = replace(text, "ontology \"B\" { concept \"Couple\" { \"Left\": INTEGER \"Right\": INTEGER } }\n", "");
    text = replace(text, " ontology \"A\" {", " {");
    text = replace(text, " ontology \"B\" {", " {");
    const spec::Specification s = spec::parse(text);
    CHECK(s.ontologies.size() == 2 && s.ontologies[0].inferred && s.ontologies[0].name == "Maker" &&
          s.ontologies[0].text.find("concept \"Pair\" { \"Left\": INTEGER \"Right\": INTEGER }") != std::string::npos &&
          s.ontologies[1].text.find("concept \"Couple\" { \"Left\": INTEGER \"Right\": INTEGER }") != std::string::npos);
    const auto r = spec::run(s);
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified && r.intents.size() == 1 && r.intents[0].outputs == (std::vector<std::string>{"7"}));
    const spec::Specification h = spec::parse(read("house_declarative.orch"));
    const auto syn = spec::gen::synthesise(h);
    CHECK(std::none_of(syn.spec.ontologies.begin(), syn.spec.ontologies.end(), [](const spec::OntologyDecl& o) { return o.inferred; }));
    // declarative: S.f.p.F in the rules makes p a record parameter; the caller fills one and passes it
    const auto o = spec::gen::synthesise(spec::parse(read("orders_declarative.orch")));
    CHECK(o.failures.empty());
    bool param = false, filled = false;
    for (const auto& sv : o.spec.services)
        for (const auto& f : sv.functions) {
            for (const auto& p : f.params) param = param || (sv.name == "Store" && p.name == "item" && p.concept_name == std::string("Item"));
            if (sv.name == "Shop") filled = std::any_of(sv.records.begin(), sv.records.end(), [](const auto& r) { return r.second == "Item"; });
        }
    CHECK(param && filled);
    std::size_t inferred = 0;
    for (const auto& on : o.spec.ontologies)
        if (on.inferred && on.text.find("concept \"Item\" { \"Qty\": INTEGER \"Price\": INTEGER }") != std::string::npos) ++inferred;
    CHECK(inferred == 2);
    const auto ro = spec::run(spec::parse(read("orders_declarative.orch")));
    if (!ro.certified) std::cerr << ro.to_string();
    CHECK(ro.certified && ro.intents.size() == 2 && ro.intents[0].outputs == (std::vector<std::string>{"3", "8"}));
    // the same system written (R) and placed (S): the same answers
    for (const char* form : {"orders.orch", "orders_placed.orch"}) {
        const auto rf = spec::run(spec::parse(read(form)));
        if (!rf.certified) std::cerr << rf.to_string();
        CHECK(rf.certified && rf.intents.size() == 2 && rf.intents[0].outputs == ro.intents[0].outputs &&
              rf.intents[1].outputs == ro.intents[1].outputs);
    }
}

// A partial function gives its value and whether it was defined: `x, ok := f(…)`, ok tested;
// anywhere else it is refused where it is written
static void test_partial_functions() {
    const std::string text =
        "architecture P;\nlocation L { var out : DOUBLE = 0 in [-10, 10]; }\n"
        "service S at L {\n  local v : DOUBLE;\n  local ok : INTEGER;\n"
        "  function f(a : INTEGER, b : INTEGER) -> DOUBLE\n    requires a in [-5, 5] exact;\n    requires b in [-5, 5] exact;\n  {\n"
        "    v, ok := atan2(b, a);\n"
        "    if (ok == 1) { out := v; } else { out := 9; }\n"
        "    return out;\n  }\n}\n"
        "intent origin : S.f(0, 0);\nintent east : S.f(1, 0);\n";
    const auto r = spec::run(spec::parse(text));
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified && r.intents.size() == 2);
    std::map<std::string, std::string> out;
    for (const auto& ic : r.intents) out[ic.intent] = ic.outputs.empty() ? "" : ic.outputs[0];
    CHECK(out["origin"] == "9" && out["east"] == "0");  // atan2(0, 0) undefined: ok is 0; atan2(0, 1) = 0
    // a bare application, one inside an expression or a condition: refused at its line
    CHECK(parse_fails_at(replace(text, "v, ok := atan2(b, a);", "v := atan2(b, a); ok := 1;"), 10));
    CHECK(parse_fails_at(replace(text, "v, ok := atan2(b, a);", "v, ok := atan2(b, a) + 1;"), 10));
    CHECK(parse_fails_at(replace(text, "if (ok == 1)", "if (sqrt(a) > 1 && ok == 1)"), 11));
    CHECK(parse_fails_at(replace(text, "v, ok := atan2(b, a);", "v, ok := atan2(b / a, a);"), 10));
    // ok never tested
    CHECK(parse_fails_at(replace(text, "if (ok == 1) { out := v; } else { out := 9; }", "out := v;"), 10));
    // v read where ok may be 0: on the other branch, after the test, or before it
    CHECK(parse_fails_at(replace(text, "else { out := 9; }", "else { out := v; }"), 11));
    CHECK(parse_fails_at(replace(text, "    return out;", "    out := v;\n    return out;"), 12));
    CHECK(parse_fails_at(replace(text, "if (ok == 1) {", "out := v + 1;\n    if (ok == 1) {"), 11));
    // the tests that decide ok: ok != 0, a conjunction; v assigned again is v's own
    CHECK(spec::parse(replace(text, "if (ok == 1)", "if (ok != 0 && a > 0)")).services.size() == 1);
    // (v := 9 where ok is 0 unbinds v there; on the join v is still bound on the other way: refused)
    CHECK(parse_fails_at(replace(text, "if (ok == 1) { out := v; } else { out := 9; }",
                                 "if (ok == 0) { v := 9; } else { skip; }\n    out := v;"), 12));
    CHECK(spec::parse(replace(text, "if (ok == 1) { out := v; } else { out := 9; }",
                              "if (ok == 0) { out := 9; } else { out := v; }")).services.size() == 1);
    // total with a constant: a division by 2, a square
    CHECK(spec::parse(replace(text, "if (ok == 1) { out := v; }", "if (ok == 1) { out := v / 2 + pow(v, 2); }")).services.size() == 1);
}

// An obligation the intervals leave open (b - a where a < b: relational) decided bit-precisely --
// proved, with its certificate; violated (b - a alone), with a counterexample replayed
static void test_bitprecise_obligations() {
    const std::string text =
        "architecture B;\nlocation L { var d : INTEGER = 0 in [0, 100]; }\nservice S at L {\n"
        "  function f(a : INTEGER, b : INTEGER) -> INTEGER\n    requires a in [0, 100] exact;\n    requires b in [0, 100] exact;\n  {\n"
        "    if (a < b) { d := b - a; } else { d := a - b; }\n    return d;\n  }\n}\nintent i : S.f(3, 10);\n";
    spec::RunOptions intervals;
    intervals.obligation_seconds = 0;
    const auto r0 = spec::run(spec::parse(text), intervals);
    CHECK(!r0.unproven.empty());  // the intervals alone: b - a ∈ [-99, 100]
    const auto r = spec::run(spec::parse(text));
    if (!r.certified) std::cerr << r.to_string();
    CHECK(r.certified && r.unproven.empty() && !r.bitprecise.empty() && r.bitprecise[0].find("LRAT") != std::string::npos);
    const auto bad = spec::run(spec::parse(replace(text, "if (a < b) { d := b - a; } else { d := a - b; }", "d := b - a;")));
    CHECK(!bad.certified && !bad.unproven.empty() && bad.unproven[0].find("violated: replayed") != std::string::npos);
}

int main() {
    test_parser();
    test_bitprecise_obligations();
    test_partial_functions();
    test_inject();
    test_certified();
    test_refused();
    test_not_correct();
    test_records_and_hml();
    test_data_conditions();
    test_declare_against_definitions();
    test_generation();
    test_equations_and_declare_on_runs();
    test_ecs();
    test_tbox();
    test_polyhedra();
    test_correlations();
    test_polyadic();
    test_synthesis();
    test_control();
    test_house();
    test_ide();
    test_data_types();
    test_inferred_ontologies();
    test_plain_english();
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "spec tests passed\n";
    return 0;
}
