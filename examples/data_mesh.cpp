// formallogic -- Fig. 1 of G. Bergami, "Towards automating microservices
// orchestration through data-driven evolutionary architectures", Service
// Oriented Computing and Applications 18 (2024) 1-12: a data mesh.
// GNU GPL v3 or later (see COPYING).
//
// The figure: three users, each with an app (Purchaser: Buy/Review App; CEO:
// Business Intelligence; Data Scientist: SysAdmin), all going through a
// Microservice Middleware to five microservices, each in its own container:
//   A  Enterprise Data       (SQL; the ERP: sales, purchasing, warehouse, finance), query q_A
//   B  OnLine Social Network (graph database), query q_B
//   C  Internal Reports      (documents), query q_C
//   D  Data Processing
//   E  Machine Learning
//
// Here: each container is an ambient; a microservice's database is the
// variables of its ambient (only its functions reach them: q_A, q_B, q_C);
// the middleware is a microservice too, whose functions are the apps' entry
// points; the users are the clients.  Every microservice has its own ontology.
// The calls, and so the directed alignments (left = the caller's ontology):
//   Middleware -> A   the purchase: a probe "buy product", discovered (Enterprise.buy)
//   Middleware -> B   the review
//   Middleware -> E   the recommendations
//   Middleware -> D   the CEO's report
//   D -> A, D -> B    the figures to summarise (B by a probe "average rating", discovered)
//   D -> C            the summary, a record of D's ontology stored as a report of C's
//   B -> E            a new review feeds the model
//   E -> B            a recommendation reads the ratings (a probe with an exact match)
// B and E call each other: (B, E) and (E, B) are two distinct alignments.
// As in a data mesh, no two microservices share a container: no shared
// memory, hence no race; they only exchange values by calls.
#include <iostream>
#include <memory>
#include <set>

#include "onto/services.hpp"

using namespace onto;
using namespace onto::svc;
using amb::arch::Interval;
using mdf::Int;
using mdf::Number;
using mdf::Rational;
using mdf::Var;
namespace A = amb::arch;

/// The embedding: bigram similarity, or ConceptNet Numberbatch if a file is given.
static onto::Embedding* embedding = nullptr;

struct Mesh {
    amb::nat stock, revenue, sum, count, rep_revenue, rep_rating, model;
};

/// The architecture of Fig. 1, with the given users.
static Mesh build(ServiceArchitecture& s, const std::set<std::string>& users) {
    Mesh m{};
    for (const char* l : {"Middleware", "EnterpriseData", "SocialNetwork", "InternalReports", "DataProcessing", "MachineLearning"})
        s.location(l);

    // ---------------------------------------------------------------- A: Enterprise Data (SQL)
    s.service("Enterprise", "EnterpriseData", Ontology::parse(R"("ERP" {
        concept "Product" { "Product Code": INTEGER "Price": DOUBLE "Stock": INTEGER }
        concept "Sale" { "Product Code": INTEGER "Quantity": INTEGER "Amount": DOUBLE } })"));
    m.stock = s.variable("EnterpriseData", "stock", Number(10), Interval::at_least(Rational(0)), NativeType::INTEGER);
    m.revenue = s.variable("EnterpriseData", "revenue", Number(0), Interval::at_least(Rational(0)));
    {
        const amb::nat code = s.local("Enterprise", "code", NativeType::INTEGER);
        const amb::nat quantity = s.local("Enterprise", "quantity", NativeType::INTEGER);
        const amb::nat sold = s.local("Enterprise", "sold", NativeType::INTEGER);
        A::Api api;
        api.input(quantity, Interval::closed(Rational(1), Rational(5)));
        s.define("Enterprise", Function{"buy", {{"product code", code}, {"quantity", quantity}},
            stm(A::ite(mdf::ge(Var(m.stock), Var(quantity)),
                       A::seq({A::assign(m.stock, Var(m.stock) - Var(quantity)),
                               A::assign(m.revenue, Var(m.revenue) + Int(20) * Var(quantity)),
                               A::assign(sold, Var(quantity))}),
                       A::assign(sold, Int(0)))),
            Var(sold), NativeType::INTEGER, api});
        s.define("Enterprise", Function{"total_revenue", {}, stm(A::skip()), Var(m.revenue), {}, {}});  // read-only
    }

    // ---------------------------------------------------------------- B: OnLine Social Network (GDB)
    s.service("Social", "SocialNetwork", Ontology::parse(R"("OSN" {
        concept "Review" { "Item": INTEGER "Stars": INTEGER "Author": STRING } })"));
    m.sum = s.variable("SocialNetwork", "stars", Number(0), Interval::at_least(Rational(0)));
    m.count = s.variable("SocialNetwork", "reviews", Number(0), Interval::at_least(Rational(0)));
    {
        const amb::nat item = s.local("Social", "item", NativeType::INTEGER), stars = s.local("Social", "stars", NativeType::INTEGER);
        const amb::nat ack = s.local("Social", "ack");
        A::Api api;
        api.input(stars, Interval::closed(Rational(1), Rational(5)));
        s.define("Social", Function{"post_review", {{"item", item}, {"stars", stars}},
            seq({stm(A::seq({A::assign(m.sum, Var(m.sum) + Var(stars)), A::assign(m.count, Var(m.count) + Int(1))})),
                 stm(A::call(ack, "Learning", "learn", {Var(item), Var(stars)}))}),   // B -> E
            Var(ack), {}, api});
        const amb::nat which = s.local("Social", "which", NativeType::INTEGER), mean = s.local("Social", "mean");
        s.define("Social", Function{"mean_stars", {{"item", which}},
            stm(A::ite(mdf::gt(Var(m.count), Int(0)), A::assign(mean, Var(m.sum) / Var(m.count)), A::assign(mean, Int(0)))),
            Var(mean), {}, {}});
    }

    // ---------------------------------------------------------------- C: Internal Reports (DOC)
    s.service("Reports", "InternalReports", Ontology::parse(R"("Documents" {
        concept "Report" { "Revenue": DOUBLE "Rating": DOUBLE } })"));
    m.rep_revenue = s.variable("InternalReports", "revenue", Number(0));
    m.rep_rating = s.variable("InternalReports", "rating", Number(0));
    {
        const Record report = s.record("Reports", "report", "Report");
        s.define("Reports", Function{"store", {{"report", report}},
            stm(A::seq({A::assign(m.rep_revenue, Var(*report.field("Revenue"))),
                        A::assign(m.rep_rating, Var(*report.field("Rating")))})),
            Int(1), NativeType::INTEGER, {}});
    }

    // ---------------------------------------------------------------- D: Data Processing
    s.service("Processing", "DataProcessing", Ontology::parse(R"("ETL" {
        concept "Summary" { "Total Revenue": DOUBLE "Average Rating": DOUBLE } })"));
    {
        const amb::nat item = s.local("Processing", "item", NativeType::INTEGER), ok = s.local("Processing", "ok");
        const Record summary = s.record("Processing", "summary", "Summary");
        s.define("Processing", Function{"summarise", {{"item", item}},
            seq({stm(A::call(*summary.field("Total Revenue"), "Enterprise", "total_revenue", {})),   // D -> A
                 probe(*summary.field("Average Rating"), "average rating", {{"item", Var(item)}}), // D -> B, discovered
                 call(ok, "Reports", "store", {summary})}),                                        // D -> C, a record
            Var(*summary.field("Total Revenue")), {}, {}});
    }

    // ---------------------------------------------------------------- E: Machine Learning
    s.service("Learning", "MachineLearning", Ontology::parse(R"("Model" {
        concept "Prediction" { "Item": INTEGER "Score": DOUBLE } })"));
    m.model = s.variable("MachineLearning", "model", Number(0));
    {
        const amb::nat item = s.local("Learning", "item", NativeType::INTEGER), stars = s.local("Learning", "stars", NativeType::INTEGER);
        s.define("Learning", Function{"learn", {{"item", item}, {"stars", stars}},
            stm(A::assign(m.model, Var(stars))), Int(1), {}, {}});
        const amb::nat wanted = s.local("Learning", "wanted", NativeType::INTEGER), mean = s.local("Learning", "mean");
        s.define("Learning", Function{"recommend", {{"item", wanted}},
            probe(mean, "mean_stars", {{"item", Var(wanted)}}),                                   // E -> B, exact match
            Var(m.model) + Var(mean), {}, {}});
    }

    // ---------------------------------------------------------------- the Microservice Middleware
    s.service("Gateway", "Middleware", Ontology::parse(R"("API" {
        concept "Request" { "Item": INTEGER "Amount": INTEGER "Rating": INTEGER } })"));
    {
        // Buy/Review App (Purchaser): buy, review, get recommendations
        const amb::nat item = s.local("Gateway", "item", NativeType::INTEGER), amount = s.local("Gateway", "amount", NativeType::INTEGER);
        const amb::nat rating = s.local("Gateway", "rating", NativeType::INTEGER);
        const amb::nat bought = s.local("Gateway", "bought"), ack = s.local("Gateway", "ack"), rec = s.local("Gateway", "rec");
        A::Api api;
        api.input(amount, Interval::closed(Rational(1), Rational(5))).input(rating, Interval::closed(Rational(1), Rational(5)));
        s.define("Gateway", Function{"buy_review_app", {{"item", item}, {"amount", amount}, {"rating", rating}},
            seq({probe(bought, "buy product", {{"product code", Var(item)}, {"quantity", Var(amount)}}),  // discovered
                 stm(A::call(ack, "Social", "post_review", {Var(item), Var(rating)})),
                 stm(A::call(rec, "Learning", "recommend", {Var(item)}))}),
            Var(rec), {}, api});
        // Business Intelligence (CEO): read-only figures, through Data Processing
        const amb::nat what = s.local("Gateway", "what", NativeType::INTEGER), figures = s.local("Gateway", "figures");
        s.define("Gateway", Function{"business_intelligence", {{"item", what}},
            stm(A::call(figures, "Processing", "summarise", {Var(what)})), Var(figures), {}, {}});
        // SysAdmin (Data Scientist): full control, e.g. retraining the model
        const amb::nat i2 = s.local("Gateway", "i2", NativeType::INTEGER), st2 = s.local("Gateway", "st2", NativeType::INTEGER);
        const amb::nat done = s.local("Gateway", "done");
        s.define("Gateway", Function{"sysadmin", {{"item", i2}, {"stars", st2}},
            stm(A::call(done, "Learning", "learn", {Var(i2), Var(st2)})), Var(done), {}, {}});
    }

    if (users.contains("purchaser")) s.client("purchaser", "Gateway", "buy_review_app");
    if (users.contains("ceo")) s.client("ceo", "Gateway", "business_intelligence");
    if (users.contains("data_scientist")) s.client("data_scientist", "Gateway", "sysadmin");
    return m;
}

static void run(const std::string& user, const std::vector<Number>& inputs) {
    ServiceArchitecture s(*embedding);
    const Mesh m = build(s, {user});
    const A::Architecture arch = s.lower();
    const A::Compiled c = arch.compile();
    auto g = amb::concrete_lts(c.system, c.defs, c.regs, inputs, 2000000);
    std::set<std::string> finals;
    std::set<size_t> has;
    bool aborted = false;
    for (const auto& t : g.lts.R) has.insert(t.src);
    for (const auto& a : g.lts.A) aborted = aborted || a.find("@abort:") != std::string::npos;
    for (size_t k = 0; k < g.states.size(); ++k)
        if (!has.contains(k)) {
            const auto& st = g.states[k]->store;
            auto v = [&](amb::nat x) { return st.contains(x) ? st.at(x).to_string() : std::string("-"); };
            finals.insert("answer=" + v(*arch.clients()[0].result) + "  stock=" + v(m.stock) + " revenue=" + v(m.revenue) +
                          " stars=" + v(m.sum) + " reviews=" + v(m.count) + " model=" + v(m.model) +
                          " report=(" + v(m.rep_revenue) + ", " + v(m.rep_rating) + ")");
        }
    std::cout << user << ": " << g.states.size() << " states, " << g.lts.R.size() << " transitions"
              << (g.complete ? "" : " (bound reached)") << (aborted ? ", ABORTED (input outside the contract)" : "") << "\n";
    for (const auto& f : finals) std::cout << "    final: " << f << "\n";
}

int main(int argc, char** argv) {
    // usage: data_mesh [numberbatch-19.08.txt.gz | numberbatch-en-19.08.txt.gz] [--average]
    std::unique_ptr<onto::Embedding> owned;
    if (argc > 1) {
        const bool avg = argc > 2 && std::string(argv[2]) == "--average";
        std::cout << "loading " << argv[1] << " (English entries" << (avg ? ", multi-word names averaged" : "") << ")...\n";
        owned = std::make_unique<Numberbatch>(argv[1], "en", 0.8, avg ? Numberbatch::Phrases::average : Numberbatch::Phrases::lookup);
    } else {
        owned = std::make_unique<DiceDistance>();
    }
    embedding = owned.get();
    ServiceArchitecture s(*embedding);
    build(s, {"purchaser", "ceo", "data_scientist"});
    const A::Architecture arch = s.lower();  // static: alignments and probes resolved before deployment

    std::cout << "== the microservices of Fig. 1, with their API ontologies (function headers are concepts)\n";
    for (const char* n : {"Gateway", "Enterprise", "Social", "Reports", "Processing", "Learning"})
        std::cout << s.api_ontology(n).to_barbara();

    std::cout << "\n== directed alignments: one per calling direction\n";
    for (const auto& ca : s.call_alignments()) {
        std::cout << ca.caller << " -> " << ca.callee << "   (";
        for (std::size_t i = 0; i < ca.calls.size(); ++i) std::cout << (i ? ", " : "") << ca.calls[i];
        std::cout << ")\n";
        for (const auto& l : ca.alignment->lines()) std::cout << "    " << l << "\n";
    }
    std::cout << "\n== probes (resolved at deployment)\n";
    for (const auto& d : s.discoveries()) std::cout << d.to_string() << "\n";
    std::cout << "\n== records across ontologies (element correspondence)\n";
    for (const auto& r : s.record_mappings()) {
        std::cout << r.where << ": " << r.from << " -> " << r.to << " {";
        for (const auto& [to, from] : r.fields) std::cout << " " << to << " <- " << from;
        std::cout << " }\n";
    }
    std::cout << "\n== races: " << arch.races().size() << " (one container per microservice: no shared memory)\n";

    const A::Compiled c = arch.compile();
    std::cout << "\n== contracts\n";
    for (const auto& rep : c.reports)
        if (!rep.obligations.empty()) std::cout << rep.to_string();
    for (const auto& n : c.notes) std::cout << "note: " << n << "\n";
    std::cout << "\n== deployment: finite control " << (c.control.ok ? "yes" : "no") << " (at most "
              << c.control.ambient_bound << " active ambients)\n";

    std::cout << "\n== each user's request, run on the deployed architecture\n";
    run("purchaser", {Number(7), Number(2), Number(4)});  // item 7, 2 units, 4 stars
    run("ceo", {Number(7)});
    run("data_scientist", {Number(7), Number(5)});
    run("purchaser", {Number(7), Number(9), Number(4)});   // 9 units: outside the contract
    return 0;
}
