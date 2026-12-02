// formallogic -- microservices with ontologies: function headers as concepts,
// discovery of call-like probes by ontology alignment, records passed across
// ontologies by element correspondence, all resolved before deployment.
// GNU GPL v3 or later (see COPYING).
#include <iostream>
#include <set>

#include "onto/services.hpp"

using namespace onto;
using namespace onto::svc;
using mdf::Int;
using mdf::Number;
using mdf::Var;

int main() {
    DiceDistance embedding;  // or Numberbatch("numberbatch-en-19.08.txt.gz")
    ServiceArchitecture s(embedding);
    s.location("Social");
    s.location("Micro");
    s.location("Maths");

    // X (Micro): exposes lookup(u: User) and count(n)
    s.service("X", "Micro", Ontology::parse(R"("X" { concept "User" { "Account": INTEGER "Followee": INTEGER } })"));
    const Record u = s.record("X", "u", "User");
    s.define("X", Function{"lookup", {{"u", u}}, stm(amb::arch::skip()), Var(*u.field("Account")) * Int(10), NativeType::INTEGER, {}});

    // Geometry (Maths): two functions
    s.service("Geometry", "Maths");
    const amb::nat r = s.local("Geometry", "radius"), w = s.local("Geometry", "width"), h = s.local("Geometry", "height");
    s.define("Geometry", Function{"circle_area", {{"radius", r}}, stm(amb::arch::skip()), Var(r) * Var(r) * Int(3), {}, {}});
    s.define("Geometry", Function{"rectangle_area", {{"width", w}, {"height", h}}, stm(amb::arch::skip()), Var(w) * Var(h), {}, {}});

    // Facebook (Social): passes its User to X.lookup, and probes for an area
    s.service("FB", "Social",
              Ontology::parse(R"("Facebook" { concept "User" { "Name": INTEGER "Twitter Account": INTEGER "Friend": LIST CONCEPT "User" } })"));
    const Record me = s.record("FB", "me", "User");
    const amb::nat id = s.local("FB", "id", NativeType::INTEGER), k = s.local("FB", "k"), a = s.local("FB", "a");
    s.define("FB", Function{"share", {{"id", id}},
                            seq({stm(amb::arch::assign(*me.field("Name"), Int(0))),
                                 stm(amb::arch::assign(*me.field("Twitter Account"), Var(id))),
                                 call(k, "X", "lookup", {me}),                         // a direct call, a record across ontologies
                                 probe(a, "area of circle", {{"radius", Var(id)}})}),  // a call-like probe
                            Var(k) + Var(a), {}, {}});
    s.client("alice", "FB", "share");

    std::cout << "== API ontology of Geometry (function headers are concepts)\n" << s.api_ontology("Geometry").to_barbara();
    const auto arch = s.lower();  // static: before deployment
    std::cout << "\n== discoveries\n";
    for (const auto& d : s.discoveries()) std::cout << d.to_string() << "\n";
    std::cout << "\n== element correspondences\n";
    for (const auto& m : s.record_mappings()) {
        std::cout << m.where << ": " << m.from << " -> " << m.to << " {";
        for (const auto& [p, a2] : m.fields) std::cout << " " << m.to << "." << p << " <- " << a2;
        std::cout << " }\n";
    }
    std::cout << "\n== directed alignments, one per calling direction\n";
    for (const auto& ca : s.call_alignments()) {
        std::cout << ca.caller << " -> " << ca.callee << "  (";
        for (std::size_t i = 0; i < ca.calls.size(); ++i) std::cout << (i ? ", " : "") << ca.calls[i];
        std::cout << ")\n";
        for (const auto& l : ca.alignment->lines()) std::cout << "  " << l << "\n";
    }
    const auto c = arch.compile();
    std::cout << "\n== deployed: finite control " << (c.control.ok ? "yes" : "no") << "\n";
    amb::nat result = 0;
    for (const auto& cl : arch.clients()) result = *cl.result;
    auto g = amb::concrete_lts(c.system, c.defs, c.regs, {Number(4)});
    std::set<size_t> has;
    for (const auto& t : g.lts.R) has.insert(t.src);
    for (size_t q = 0; q < g.states.size(); ++q)
        if (!has.contains(q)) std::cout << "alice(4) = " << g.states[q]->store.at(result).to_string() << "  (4·10 + 3·4²)\n";
    return 0;
}
