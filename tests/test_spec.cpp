// formallogic -- tests of the orchestration language: the parser (against the
// grammar's rules), the driver (composition, pruning, verification,
// properties, pathways) and the certified cost.
// GNU GPL v3 or later (see COPYING).
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>

#include "spec/spec.hpp"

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

int main() {
    test_parser();
    test_certified();
    test_refused();
    test_not_correct();
    test_records_and_hml();
    test_data_conditions();
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "spec tests passed\n";
    return 0;
}
