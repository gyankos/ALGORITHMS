// formallogic -- the exports of the IDE and dashboard (see spec/ide.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/ide.hpp"

#include "christine/christine.hpp"
#include "spec/caf.hpp"
#include "spec/tbox.hpp"

#include <regex>
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <functional>
#include <set>
#include <sstream>

#include "onto/alignment.hpp"
#include "onto/similarity.hpp"
#include "spec/generate.hpp"
#include "spec/json.hpp"
#include "spec/place.hpp"
#include "spec/spec.hpp"

namespace spec::ide {

namespace {

using json::Value;
namespace fs = std::filesystem;

std::string canonical(const std::string& p) {
    std::error_code ec;
    const auto c = fs::weakly_canonical(fs::absolute(p, ec), ec);
    return ec ? p : c.string();
}

FileReader reader(const Buffers& buffers) {
    std::map<std::string, std::string> b;
    for (const auto& [k, v] : buffers) b[canonical(k)] = v;
    return [b](const std::string& path) -> std::optional<std::string> {
        if (auto it = b.find(path); it != b.end()) return it->second;
        std::ifstream in(path, std::ios::binary);
        if (!in) return std::nullopt;
        std::stringstream ss;
        ss << in.rdbuf();
        return ss.str();
    };
}

Value position(const SourcePosition& p) {
    return Value::object().set("file", p.file).set("line", p.line).set("column", p.column).set("offset", p.offset);
}

Value injection(const Injection& i) {
    Value children = Value::array();
    for (const auto& c : i.children) children.push(injection(c));
    return Value::object()
        .set("file", i.file)
        .set("written", i.written)
        .set("from", i.from)
        .set("line", i.line)
        .set("column", i.column)
        .set("length", i.end - i.begin)
        .set("error", i.error)
        .set("children", children);
}

void injection_errors(const Injection& i, Value& diags) {
    for (const auto& c : i.children) {
        if (!c.error.empty())
            diags.push(Value::object()
                           .set("file", c.from)
                           .set("line", c.line)
                           .set("column", c.column)
                           .set("endColumn", c.column + static_cast<int>(c.end - c.begin))
                           .set("severity", "error")
                           .set("message", c.error));
        injection_errors(c, diags);
    }
}

std::string type_name(onto::NativeType t) { return onto::to_string(t); }

Value interval(const Interval& r) {
    std::ostringstream o;
    o << r.to_string();
    return o.str();
}

Value symbols(const Specification& s, const std::vector<OntologyDecl>& from_christine = {}) {
    Value services = Value::array();
    for (const auto& sv : s.services) {
        Value fs_ = Value::array();
        for (const auto& f : sv.functions) {
            Value ps = Value::array();
            for (const auto& p : f.params) {
                Value v = Value::object().set("name", p.name).set("type", p.concept_name ? "concept \"" + *p.concept_name + "\"" : type_name(p.type));
                // its requires, as data: the bounds (null: infinite), open or closed; none: unconstrained
                for (const auto& c : f.contract)
                    if (c.kind == ContractItem::Kind::requires_ && c.name == p.name) {
                        const auto& lo = c.range.lo();
                        const auto& hi = c.range.hi();
                        v.set("lo", lo.finite() ? Value(lo.value.to_double()) : Value())
                            .set("hi", hi.finite() ? Value(hi.value.to_double()) : Value())
                            .set("lo_open", lo.open)
                            .set("hi_open", hi.open)
                            .set("range", c.range.to_string());
                    }
                ps.push(v);
            }
            Value contract = Value::array();
            for (const auto& c : f.contract)
                contract.push(std::string(c.kind == ContractItem::Kind::requires_ ? "requires " + c.name
                                          : c.kind == ContractItem::Kind::ensures  ? std::string("ensures result")
                                                                                   : "bounds " + c.name) +
                              " in " + c.range.to_string());
            fs_.push(Value::object()
                         .set("name", f.name)
                         .set("params", ps)
                         .set("result", f.result_type ? Value(type_name(*f.result_type)) : Value())
                         .set("contract", contract)
                         .set("body", f.has_body));
        }
        Value locals = Value::array();
        for (const auto& [n, t] : sv.locals) locals.push(Value::object().set("name", n).set("type", type_name(t)));
        services.push(Value::object()
                          .set("name", sv.name)
                          .set("location", sv.location)
                          .set("ontology", sv.ontology ? Value(*sv.ontology) : Value())
                          .set("functions", fs_)
                          .set("locals", locals));
    }
    Value locations = Value::array();
    for (const auto& l : s.locations) {
        Value vs = Value::array();
        for (const auto& v : l.variables)
            vs.push(Value::object()
                        .set("name", v.name)
                        .set("type", type_name(v.type))
                        .set("init", v.init ? Value(v.init->to_string()) : Value())
                        .set("range", v.range ? interval(*v.range) : Value()));
        locations.push(Value::object().set("name", l.name).set("variables", vs));
    }
    Value ontologies = Value::array();
    // a fully declarative specification declares none: the ontology its TBox describes
    std::vector<OntologyDecl> shown = s.ontologies;
    bool derived = false;
    if (shown.empty() && from_christine.empty())
        if (auto t = tbox::ontology_of_tbox(s)) {
            shown.push_back(*t);
            derived = true;
        }
    const std::size_t written = shown.size();
    shown.insert(shown.end(), from_christine.begin(), from_christine.end());
    for (std::size_t k = 0; k < shown.size(); ++k) {
        const OntologyDecl& o = shown[k];
        Value cs = Value::array();
        try {
            const auto on = onto::Ontology::parse(o.text);
            for (const auto& c : on.declarations()) {
                Value fs_ = Value::array();
                for (const auto& f : c.fields)
                    fs_.push(Value::object()
                                 .set("name", f.name)
                                 .set("list", f.list)
                                 .set("type", f.type ? Value(type_name(*f.type)) : Value())
                                 .set("concept", f.target.empty() ? Value() : Value(f.target)));
                cs.push(Value::object().set("name", c.name).set("fields", fs_));
            }
        } catch (const std::exception&) {
        }
        // derived: from the TBox ("tbox"), from a Christine module's records ("christine"), else declared
        ontologies.push(Value::object().set("name", o.name).set("concepts", cs).set("derived", k >= written || derived || o.inferred)
                            .set("from", k >= written ? "christine" : derived ? "tbox" : o.inferred ? "inferred" : ""));
    }
    Value intents = Value::array();
    for (const auto& i : s.intents) {
        Value data = Value::array();
        for (const auto& d : i.data) data.push(d.to_string());
        intents.push(Value::object().set("name", i.name).set("service", i.service).set("function", i.function).set("data", data));
    }
    Value props = Value::array();
    for (const auto& p : s.properties) props.push(Value::object().set("name", p.name).set("text", p.to_string()));
    Value paths = Value::array();
    for (const auto& w : s.pathways)
        paths.push(Value::object()
                       .set("text", w.to_string())
                       .set("kind", w.kind == Pathway::Kind::require  ? "require"
                                    : w.kind == Pathway::Kind::forbid ? "forbid"
                                    : w.kind == Pathway::Kind::disable ? "disable"
                                                                        : "leadsto")
                       .set("from", w.from)
                       .set("to", w.to)
                       .set("formula", w.formula().to_string()));
    Value eqs = Value::array();
    for (const auto& e : s.equations) eqs.push(Value::object().set("name", e.name).set("least", e.least).set("text", e.body.to_string()));
    return Value::object()
        .set("name", s.name)
        .set("services", services)
        .set("locations", locations)
        .set("ontologies", ontologies)
        .set("intents", intents)
        .set("properties", props)
        .set("pathways", paths)
        .set("equations", eqs)
        .set("tariff", s.tariff ? Value(s.tariff->to_double()) : Value())
        .set("threshold", s.threshold ? Value(*s.threshold) : Value())
        .set("polyadic", s.polyadic);
}

/// What the outline gives: the source, the declarations, the diagnostics, the symbols.
struct Outlined {
    Source source;
    std::optional<Specification> spec;
    Value json;
};

Outlined outline_of(const std::string& path, const Buffers& buffers) {
    Outlined out;
    const auto read = reader(buffers);
    const std::string file = canonical(path);
    Value diags = Value::array();
    const auto content = read(file);
    if (!content) {
        diags.push(Value::object().set("file", file).set("line", 1).set("column", 1).set("severity", "error").set("message", "cannot read " + path));
        out.json = Value::object().set("root", file).set("diagnostics", diags);
        return out;
    }
    try {
        out.source = expand(*content, file, read, true);
    } catch (const ParseError& e) {
        diags.push(Value::object().set("file", e.file.empty() ? file : e.file).set("line", e.line).set("column", e.column).set("severity", "error").set("message", e.message));
        out.json = Value::object().set("root", file).set("diagnostics", diags);
        return out;
    }
    injection_errors(out.source.root, diags);
    try {
        out.spec = parse(out.source);
    } catch (const ParseError& e) {
        diags.push(Value::object()
                       .set("file", e.file.empty() ? file : e.file)
                       .set("line", e.line)
                       .set("column", e.column)
                       .set("severity", "error")
                       .set("message", e.message));
    }
    Value files = Value::array();
    for (const auto& [f, t] : out.source.files) files.push(f);
    Value decls = Value::array();
    if (out.spec)
        for (const auto& d : out.spec->declarations) {
            const auto b = out.source.at(d.begin), e = out.source.at(d.end);
            decls.push(Value::object()
                           .set("kind", d.kind)
                           .set("name", d.name)
                           .set("file", b.file)
                           .set("line", b.line)
                           .set("column", b.column)
                           .set("endLine", e.line)
                           .set("endColumn", e.column));
        }
    // the Christine modules: where each script is (a block of a file, a whole .christine file)
    Value modules = Value::array();
    if (out.spec)
        for (const auto& m : out.spec->christine) {
            Value v = Value::object();
            if (m.file.empty()) {
                // (from its first line: an injected .christine file's text starts there, in that file)
                const std::size_t from = m.begin + (!m.text.empty() && m.text[0] == '\n' ? 1 : 0);
                const auto b = out.source.at(from), e = out.source.at(m.begin + m.text.size());
                const bool whole = b.file != out.source.at(m.begin).file;
                v.set("file", b.file).set("whole", whole);
                if (!whole) v.set("line", b.line).set("column", b.column).set("endLine", e.line).set("endColumn", e.column);
            } else {
                const fs::path f = fs::path(file).parent_path() / m.file;
                v.set("file", fs::weakly_canonical(f).string()).set("whole", true);
            }
            const auto name = christine::sentences(m.text);
            std::string module;
            for (const auto& x : name)
                if (x.k == christine::Sentence::K::module) {
                    module = x.text.substr(x.text.find_first_of(" \t\n") == std::string::npos ? 0 : x.text.find_first_of(" \t\n") + 1);
                    break;
                }
            modules.push(v.set("module", module));
        }
    out.json = Value::object()
                   .set("root", file)
                   .set("files", files)
                   .set("christine", modules)
                   .set("injections", injection(out.source.root))
                   .set("diagnostics", diags)
                   .set("declarations", decls)
                   .set("symbols", out.spec ? symbols(*out.spec) : Value());
    return out;
}

// ---------------------------------------------------------------- the dashboard

/// The specification deployed, in the language's own syntax, one block per declaration -- for a
/// declarative specification (functions without bodies, activities to place) the one generated:
/// its locations, services and functions with their While bodies, the rules over S.f.  Each block
/// lists where it comes from: its own declaration, and for what was generated the declarations
/// (properties, the TBox) it was generated from.
Value blocks(const Specification& s, const Source& src, const Report& rep, std::string* text = nullptr) {
    // as deployed: generated, placed, its probes resolved to the calls of their alignments
    const Specification& d = rep.deployed ? *rep.deployed : rep.synthesis ? rep.synthesis->spec : s;
    Value out = Value::array();
    auto origin = [&](const Declaration& x) {
        const auto p = src.at(x.begin);
        return Value::object().set("kind", x.kind).set("name", x.name).set("file", p.file).set("line", p.line).set("column", p.column);
    };
    auto declared = [&](const std::string& kind, const std::string& name) -> const Declaration* {
        for (const auto& x : s.declarations)
            if (x.kind == kind && x.name == name) return &x;
        return nullptr;
    };
    // the deployed rules mentioning a name ("S.f", "S.", "L."): where generated code comes from
    std::vector<std::pair<std::string, std::string>> rules;  // (property or equation name, its deployed text)
    for (const auto& p : d.properties) rules.emplace_back(p.name, p.to_string());
    for (const auto& e : d.equations) rules.emplace_back(e.name, e.body.to_string());
    auto from_rules = [&](const std::string& needle, Value& origins) {
        auto mentions = [&](const std::string& t) {
            for (auto at = t.find(needle); at != std::string::npos; at = t.find(needle, at + 1))
                if (at == 0 || !(std::isalnum(static_cast<unsigned char>(t[at - 1])) || t[at - 1] == '_' || t[at - 1] == '.')) return true;
            return false;
        };
        for (const auto& [n, t] : rules)
            if (mentions(t)) {
                const Declaration* x = declared("property", n);
                if (!x) x = declared("equation", n);
                if (x) origins.push(origin(*x));
            }
    };
    auto block = [&](const std::string& kind, const std::string& name, const std::string& t, bool generated, Value origins) {
        if (text) *text += t + (t.empty() || t.back() == '\n' ? "\n" : "\n\n");
        const std::string& text_ = t;
        out.push(Value::object().set("kind", kind).set("name", name).set("text", text_).set("generated", generated).set("origins", origins));
    };
    auto own = [&](const std::string& kind, const std::string& name) {
        Value o = Value::array();
        if (const auto* x = declared(kind, name)) o.push(origin(*x));
        return o;
    };
    // the header
    {
        std::ostringstream h;
        h << "architecture " << d.name << ";\n";
        if (d.numberbatch) h << "embedding numberbatch \"" << d.numberbatch_file << "\"" << (d.average ? " average" : "") << ";\n";
        else h << "embedding bigram;\n";
        if (d.tariff) h << "tariff " << d.tariff->to_double() << " per step;\n";
        if (d.threshold) h << "threshold " << *d.threshold << ";\n";
        if (!d.automatic_sync) h << "synchronisation none;\n";
        if (!d.machine_arithmetic) h << "arithmetic exact;\n";
        if (d.polyadic) h << "concurrency polyadic;\n";
        block("architecture", d.name, h.str(), false, Value::array());
    }
    for (const auto& t : d.types)
        if (t.christine.empty()) block("type", t.name, t.to_string(), false, own("type", t.name));
    for (const auto& o : d.ontologies)
        block("ontology", o.name,
              (o.inferred ? "// inferred from the fields its service's code and the rules read and write\n" : "") + std::string("ontology ") +
                  (o.written.empty() ? o.text : o.written),
              o.inferred, own("ontology", o.name));
    for (const auto& x : s.declarations)
        if (x.kind == "tbox") block("tbox", "tbox", src.text.substr(x.begin, x.end - x.begin), false, Value::array().push(origin(x)));
    // the locations: declared, or derived from the rules (their variables, initial values, invariants)
    for (const auto& l : d.locations) {
        const Location* decl = nullptr;
        for (const auto& x : s.locations)
            if (x.name == l.name) decl = &x;
        const bool generated = !decl || decl->variables.size() != l.variables.size();
        Value o = own("location", l.name);
        if (generated) from_rules(l.name + ".", o);
        block("location", l.name, gen::print(l), generated, o);
    }
    // the services, with their functions' bodies -- generated or written
    std::set<std::string> generated_functions;
    if (rep.synthesis)
        for (const auto& g : rep.synthesis->generated) generated_functions.insert(g.owner(d).name + "." + g.in(d).name);
    for (const auto& sv : d.services) {
        bool generated = !declared("service", sv.name);
        Value o = own("service", sv.name);
        for (const auto& f : sv.functions)
            if (generated_functions.contains(sv.name + "." + f.name)) {
                generated = true;
                from_rules(sv.name + "." + f.name, o);
            }
        // (a probe resolved at deployment: the service's code is the deployment's)
        for (const auto& w : s.services)
            if (w.name == sv.name && gen::print(w) != gen::print(sv)) generated = true;
        block("service", sv.name, gen::print(sv), generated, o);
    }
    for (const auto& i : d.intents) {
        std::string args;
        for (const auto& x : i.data) args += (args.empty() ? "" : ", ") + x.to_string();
        Value o = own("intent", i.name);
        const bool placed = std::any_of(s.intents.begin(), s.intents.end(), [&](const Intent& x) { return x.name == i.name && x.service != i.service; });
        block("intent", i.name, "intent " + i.name + " : " + i.service + "." + i.function + "(" + args + ");", placed, o);
    }
    for (const auto& p : d.properties) {
        const auto orig = std::find_if(s.properties.begin(), s.properties.end(), [&](const Property& x) { return x.name == p.name; });
        const bool rewritten = orig != s.properties.end() && orig->to_string() != p.to_string();
        block("property", p.name, "property " + p.name + " : " + p.to_string() + ";", rewritten, own("property", p.name));
    }
    if (!d.equations.empty()) {
        std::string t = "equations " + d.name + " {\n";
        Value o = Value::array();
        for (const auto& e : d.equations) {
            t += std::string("  ") + (e.least ? "mu " : "nu ") + e.name + " = " + e.body.to_string() + ";\n";
            if (const auto* x = declared("equation", e.name)) o.push(origin(*x));
        }
        block("equation", "equations", t + "}", false, o);
    }
    if (!d.pathways.empty()) {
        std::string t = "pathways {\n";
        Value o = Value::array();
        for (const auto& w : d.pathways) {
            t += "  " + w.to_string() + ";\n";
            if (const auto* x = declared("pathway", w.to_string())) o.push(origin(*x));
        }
        block("pathway", "pathways", t + "}", false, o);
    }
    for (const auto& g : d.generates)
        block("generate", g.source,
              "generate " + g.source + " traces " + std::to_string(g.traces) + " length [" + std::to_string(g.min_length) + ", " + std::to_string(g.max_length) + "];",
              false, own("generate", g.source));
    return out;
}

Value aligned(const std::vector<ConceptAlignment>& cs) {
    Value out = Value::array();
    for (const auto& c : cs) {
        Value fs_ = Value::array();
        for (const auto& f : c.fields) fs_.push(Value::object().set("src", f.src).set("dst", f.dst).set("score", f.score));
        out.push(Value::object().set("src", c.concept_pair.src).set("dst", c.concept_pair.dst).set("score", c.concept_pair.score).set("fields", fs_));
    }
    return out;
}

Value alignments(const Specification& s, const Report& rep) {
    Value pairs = Value::array();
    std::unique_ptr<onto::Embedding> emb;
    try {
        if (s.numberbatch && !s.numberbatch_file.empty())
            emb = std::make_unique<onto::Numberbatch>(s.numberbatch_file, "en", 0.8,
                                                      s.average ? onto::Numberbatch::Phrases::average : onto::Numberbatch::Phrases::lookup);
    } catch (const std::exception&) {
    }
    if (!emb) emb = std::make_unique<onto::DiceDistance>();
    std::vector<std::pair<std::string, onto::Ontology>> os;
    for (const auto& o : s.ontologies) {
        try {
            os.emplace_back(o.name, onto::Ontology::parse(o.text));
        } catch (const std::exception&) {
        }
    }
    for (const auto& [a, oa] : os)
        for (const auto& [b, ob] : os) {
            if (a == b) continue;
            Value v = Value::object().set("a", a).set("b", b);
            try {
                onto::OntologyAlignment al(oa, ob, *emb);
                const auto res = al.run();
                std::vector<ConceptAlignment> cs;
                double total = 0;
                for (const auto& t : res.concepts()) {
                    ConceptAlignment c{AlignedPair{t.src.to_string(), t.dst.to_string(), t.score}, {}};
                    total += std::isfinite(t.score) ? t.score : 0;
                    for (const auto& f : res.fields(t)) c.fields.push_back(AlignedPair{f.src.to_string(), f.dst.to_string(), f.score});
                    cs.push_back(std::move(c));
                }
                v.set("cost", cs.empty() ? Value() : Value(total / static_cast<double>(cs.size()))).set("concepts", aligned(cs));
            } catch (const std::exception& e) {
                v.set("error", e.what());
            }
            pairs.push(v);
        }
    Value probes = Value::array();
    for (const auto& d : rep.probe_discoveries) {
        Value m = Value::array();
        for (const auto& [x, y] : d.mapping) m.push(Value::array().push(x).push(y));
        Value cands = Value::array();
        for (const auto& c : d.candidates) cands.push(c);
        probes.push(Value::object()
                        .set("where", d.where)
                        .set("probe", d.probe)
                        .set("chosen", d.chosen)
                        .set("exact", d.exact)
                        .set("cost", d.cost)
                        .set("mapping", m)
                        .set("candidates", cands));
    }
    Value links = Value::array();
    for (const auto& l : rep.links) {
        Value calls = Value::array();
        for (const auto& c : l.calls) calls.push(c);
        links.push(Value::object().set("caller", l.caller).set("callee", l.callee).set("calls", calls).set("alignment", aligned(l.alignment)));
    }
    return Value::object().set("pairs", pairs).set("probes", probes).set("links", links);
}

std::string pid(const std::string& n) {
    std::string o;
    for (char c : n) o += (std::isalnum(static_cast<unsigned char>(c)) ? c : '_');
    return o;
}

/// The component diagram: users as actors, services in their locations, calls, forbidden connections.
std::string plantuml(const Specification& s, const Report& rep) {
    // as deployed: generated, placed, its probes resolved to the calls of their alignments
    const Specification& d = rep.deployed ? *rep.deployed : rep.synthesis ? rep.synthesis->spec : s;
    std::ostringstream o;
    o << "@startuml\n!pragma layout smetana\nskinparam componentStyle uml2\nskinparam shadowing false\nleft to right direction\n";
    for (const auto& i : d.intents) o << "actor \"" << i.name << "\" as U_" << pid(i.name) << " [[#intent:" << i.name << "]]\n";
    std::map<std::string, std::vector<const Service*>> at;
    for (const auto& sv : d.services) at[sv.location].push_back(&sv);
    for (const auto& [loc, svs] : at) {
        o << "node \"" << loc << "\" as L_" << pid(loc) << " [[#location:" << loc << "]] {\n";
        for (const auto* sv : svs) o << "  component \"" << sv->name << "\" as S_" << pid(sv->name) << " [[#service:" << sv->name << "]]\n";
        o << "}\n";
    }
    // the probes' costs, by the call they resolved to
    std::map<std::string, double> cost;
    for (const auto& p : rep.probe_discoveries)
        if (!p.chosen.empty()) cost[p.where + " -> " + p.chosen] = p.cost;
    for (const auto& i : d.intents) o << "U_" << pid(i.name) << " --> S_" << pid(i.service) << " : " << i.function << "\n";
    // (the links of the code eliminated as dead: not drawn)
    std::set<std::string> live;
    for (const auto& sv : d.services)
        for (const auto& f : sv.functions) live.insert(sv.name + "." + f.name);
    for (const auto& l : rep.links) {
        std::string label;
        std::optional<double> c;
        bool any = false;
        for (const auto& call : l.calls) {
            const auto arrow = call.find(" -> ");
            if (arrow != std::string::npos && (!live.contains(call.substr(0, arrow)) || !live.contains(call.substr(arrow + 4)))) continue;
            any = true;
            label += (label.empty() ? "" : "\\n") + (arrow == std::string::npos ? call : call.substr(arrow + 4));
            if (cost.contains(call)) c = cost.at(call);
        }
        if (!any) continue;
        std::string colour;
        if (c) {
            const double t = std::clamp(*c / 2.0, 0.0, 1.0);
            char b[16];
            std::snprintf(b, sizeof b, "#%02x%02x40", static_cast<int>(255 * t), static_cast<int>(180 * (1 - t)) + 40);
            colour = std::string("[") + b + ",bold]";
        }
        o << "S_" << pid(l.caller) << " -" << colour << "-> S_" << pid(l.callee) << " : " << label << (c ? " (probe " + std::to_string(*c).substr(0, 4) + ")" : "") << "\n";
    }
    for (const auto& w : d.pathways)
        if (w.kind == Pathway::Kind::forbid) {
            auto head = [](const std::string& e) { return e.substr(0, e.find('.')); };
            o << "S_" << pid(head(w.from)) << " .[#red,dashed]..> S_" << pid(head(w.to)) << " : forbidden\n";
        }
    o << "@enduml\n";
    return o.str();
}

Value lts(const LtsExport& l, const Report& rep, const Specification& d) {
    Value regs = Value::array();
    for (const auto& r : l.registers) regs.push(r);
    Value stores = Value::array();
    for (const auto& st : l.stores) {
        Value v = Value::array();
        for (const auto& x : st) v.push(x);
        stores.push(v);
    }
    Value flags = Value::array();
    for (std::size_t q = 0; q < l.stores.size(); ++q) flags.push((l.aborted[q] ? 2 : 0) + (l.final[q] ? 1 : 0));
    Value edges = Value::array();
    for (const auto& e : l.edges) {
        Value r = Value::array(), w = Value::array();
        for (const auto& x : e.reads) r.push(x);
        for (const auto& x : e.writes) w.push(x);
        edges.push(Value::array().push(e.src).push(e.dst).push(e.label).push(e.location).push(e.kind).push(e.owner).push(r).push(w).push(e.user).push(e.weight).push(e.caller));
    }
    auto sets = [](const std::map<std::string, std::vector<std::size_t>>& m) {
        Value o = Value::object();
        for (const auto& [k, v] : m) {
            Value a = Value::array();
            for (auto x : v) a.push(x);
            o.set(k, a);
        }
        return o;
    };
    // the CerCo costs of the functions, the steps of each intent
    Value costs = Value::object();
    for (const auto& f : rep.functions)
        costs.set(f.function, Value::object().set("formula", f.formula).set("big_o", f.big_o).set("worst", f.worst).set("messages", f.messages));
    // the services: their functions, locations and registers (the hypernodes)
    Value services = Value::array();
    for (const auto& sv : d.services) {
        Value fs_ = Value::array();
        for (const auto& f : sv.functions) fs_.push(f.name);
        Value locals = Value::array();
        for (const auto& [n, t] : sv.locals) locals.push(sv.name + "." + n);
        Value vars = Value::array();
        for (const auto& lo : d.locations)
            if (lo.name == sv.location)
                for (const auto& v : lo.variables) vars.push(lo.name + "." + v.name);
        services.push(Value::object().set("name", sv.name).set("location", sv.location).set("functions", fs_).set("locals", locals).set("variables", vars));
    }
    Value users = Value::array();
    for (const auto& i : d.intents) users.push(Value::object().set("name", i.name).set("entry", i.service + "." + i.function));
    return Value::object()
        .set("initial", l.initial)
        .set("registers", regs)
        .set("stores", stores)
        .set("flags", flags)
        .set("edges", edges)
        .set("property_states", sets(l.property_states))
        .set("property_edges", sets(l.property_edges))
        .set("pathway_states", sets(l.pathway_states))
        .set("pathway_edges", sets(l.pathway_edges))
        .set("costs", costs)
        .set("services", services)
        .set("users", users)
        .set("tariff", d.tariff ? Value(d.tariff->to_double()) : Value());
}

Value report(const Report& r) {
    auto strings = [](const std::vector<std::string>& v) {
        Value a = Value::array();
        for (const auto& x : v) a.push(x);
        return a;
    };
    Value props = Value::array();
    for (const auto& p : r.properties) props.push(Value::object().set("name", p.name).set("text", p.text).set("holds", p.holds).set("detail", p.detail));
    Value paths = Value::array();
    for (const auto& p : r.pathways) paths.push(Value::object().set("text", p.text).set("formula", p.formula).set("holds", p.holds).set("detail", p.detail));
    Value intents = Value::array();
    for (const auto& i : r.intents)
        intents.push(Value::object()
                         .set("intent", i.intent)
                         .set("entry", i.entry)
                         .set("formula", i.formula)
                         .set("big_o", i.big_o)
                         .set("worst", i.worst)
                         .set("bound", i.bound)
                         .set("measured_min", i.measured_min)
                         .set("measured_max", i.measured_max)
                         .set("fee", i.fee)
                         .set("fee_worst", i.fee_worst)
                         .set("messages", i.messages)
                         .set("messages_big_o", i.messages_big_o)
                         .set("messages_worst", i.messages_worst)
                         .set("messages_bound", i.messages_bound)
                         .set("messages_measured_min", i.messages_measured_min)
                         .set("messages_measured_max", i.messages_measured_max)
                         .set("outputs", strings(i.outputs)));
    Value functions = Value::array();
    for (const auto& f : r.functions)
        functions.push(Value::object().set("function", f.function).set("formula", f.formula).set("big_o", f.big_o).set("worst", f.worst)
                           .set("messages", f.messages).set("messages_big_o", f.messages_big_o).set("messages_worst", f.messages_worst));
    Value tbox = Value::object().set("present", r.tbox.present).set("consistent", r.tbox.consistent).set("unsatisfiable", strings(r.tbox.unsatisfiable));
    Value ent = Value::array();
    for (const auto& [t, h] : r.tbox.entailments) ent.push(Value::object().set("text", t).set("holds", h));
    tbox.set("entailments", ent);
    Value models = Value::array();
    for (const auto& [c, m] : r.tbox.models) models.push(Value::object().set("concept", c).set("model", m));
    tbox.set("models", models).set("errors", strings(r.tbox.errors));
    Value gen_ = Value();
    if (r.synthesis) {
        Value ds = Value::array(), fs_ = Value::array();
        for (const auto& d : r.synthesis->decisions) ds.push(d.to_string(r.synthesis->spec));
        for (const auto& f : r.synthesis->failures) fs_.push(f.to_string(r.synthesis->spec));
        gen_ = Value::object().set("decisions", ds).set("failures", fs_);
    }
    return Value::object()
        .set("architecture", r.architecture)
        .set("certified", r.certified)
        .set("composed", r.composed)
        .set("verified", r.verified)
        .set("deadlock_free", r.deadlock_free)
        .set("errors", strings(r.errors))
        .set("unproven", strings(r.unproven))
        .set("properties", props)
        .set("pathways", paths)
        .set("intents", intents)
        .set("functions", functions)
        .set("tbox", tbox)
        .set("states", r.states)
        .set("transitions", r.transitions)
        .set("pruned", strings(r.pruned))
        .set("dead_code", strings(r.dead_code))
        .set("generation", gen_)
        .set("placement", r.placement ? Value(r.placement->to_string(r.placement->spec)) : Value())
        .set("christine", [&] {
            Value a = Value::array();
            for (const auto& f : r.christine)
                a.push(Value::object()
                           .set("service", f.service)
                           .set("name", f.name)
                           .set("type", f.type)
                           .set("ir", f.ir)
                           .set("code", f.code)
                           .set("structured", f.structured)
                           .set("cost", f.cost)
                           .set("big_o", f.big_o)
                           .set("theorem", f.theorem)
                           .set("called_from", strings(f.called_from))
                           .set("notes", strings(f.notes)));
            return a;
        }())
        .set("parametric", [&] {
            Value a = Value::array();
            for (const auto& l : r.parametric) {
                Value es = Value::array();
                for (const auto& e : l.edges)
                    es.push(Value::object().set("src", e.src).set("dst", e.dst).set("label", e.label()).set("action", e.action));
                a.push(Value::object()
                           .set("name", l.name)
                           .set("location", l.location)
                           .set("registers", strings(l.registers))
                           .set("parameters", l.parameters)
                           .set("nodes", l.nodes)
                           .set("initial", l.initial)
                           .set("final", l.final)
                           .set("edges", es));
            }
            return a;
        }())
        .set("races", strings(r.races))
        .set("text", r.to_string());
}

}  // namespace

std::string outline(const std::string& path, const Buffers& buffers) { return outline_of(path, buffers).json.dump(); }

std::string christine_step(const std::string& script, std::size_t upto) {
    christine::ScriptState st;
    christine::with_big_stack([&] { st = christine::execute(script, upto); });
    // offsets: the script's bytes, as JavaScript's (UTF-16) indices
    std::vector<std::size_t> u16(script.size() + 1, 0);
    {
        std::size_t n = 0;
        for (std::size_t i = 0; i < script.size();) {
            const unsigned char c = static_cast<unsigned char>(script[i]);
            const std::size_t len = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
            for (std::size_t k = 0; k < len && i + k <= script.size(); ++k) u16[i + k] = n;
            n += len == 4 ? 2 : 1;
            i += len;
        }
        u16[script.size()] = n;
    }
    auto at = [&](std::size_t b) { return static_cast<long>(u16[std::min(b, script.size())]); };
    static const char* kinds[] = {"module", "import", "decl", "theorem", "proof", "tactic", "qed", "admitted", "end"};
    Value ss = Value::array();
    for (const auto& x : st.sentences)
        ss.push(Value::object().set("kind", kinds[static_cast<int>(x.k)]).set("begin", at(x.begin)).set("end", at(x.end)).set("text", x.text));
    Value goals = Value::array();
    for (const auto& g : st.goals) {
        Value hs = Value::array();
        for (const auto& [n, t] : g.hyps) hs.push(Value::array().push(n).push(t));
        goals.push(Value::object().set("hyps", hs).set("conclusion", g.conclusion));
    }
    auto entries = [&](const std::vector<christine::BrowserEntry>& es) {
        Value a = Value::array();
        for (const auto& e : es)
            a.push(Value::object()
                       .set("name", e.name)
                       .set("kind", e.kind)
                       .set("type", e.type)
                       .set("body", e.body)
                       .set("status", e.status)
                       .set("module", e.module)
                       .set("sentence", static_cast<long>(e.sentence))
                       .set("program", e.program));
        return a;
    };
    return Value::object()
        .set("sentences", ss)
        .set("executed", static_cast<long>(st.executed))
        .set("output", [&] {
            Value a = Value::array();
            for (const auto& x : st.output) a.push(x);
            return a;
        }())
        .set("error_at", st.error_at ? Value(static_cast<long>(*st.error_at)) : Value())
        .set("error", st.error)
        .set("proving", st.proving)
        .set("goals", goals)
        .set("program", st.program)
        .set("browser", entries(st.browser))
        .set("imported", entries(st.imported))
        .dump();
}

std::string compile(const std::string& path, const Buffers& buffers, const CompileOptions& options) {
    Outlined o = outline_of(path, buffers);
    Value out = o.json;
    if (!o.spec) return out.set("compiled", false).dump();
    RunOptions ro;
    ro.max_states = options.max_states;
    ro.export_lts = options.lts;
    if (!options.intents.empty()) {
        // the clients' use cases with the data of the form: "intent u : S.f(a, b);" (a function, or an activity)
        static const std::regex one(R"(intent\s+(\w+)\s*:\s*(\w+)(?:\.(\w+))?\s*\(([^)]*)\)\s*;)");
        std::vector<Intent> given;
        for (std::sregex_iterator it(options.intents.begin(), options.intents.end(), one), end; it != end; ++it) {
            Intent i;
            i.name = (*it)[1];
            if ((*it)[3].matched) {
                i.service = (*it)[2];
                i.function = (*it)[3];
            } else {
                i.function = (*it)[2];
            }
            std::stringstream as((*it)[4].str());
            for (std::string a; std::getline(as, a, ',');) {
                a.erase(0, a.find_first_not_of(" \t"));
                a.erase(a.find_last_not_of(" \t") + 1);
                if (!a.empty()) i.data.push_back(mdf::Rational::parse(a));
            }
            given.push_back(std::move(i));
        }
        if (!given.empty()) o.spec->intents = std::move(given);
    }
    Report rep;
    try {
        rep = run(*o.spec, ro);
    } catch (const std::exception& e) {
        rep.errors.push_back(e.what());
    }
    // "line N" in the messages: a line of the text parsed (injections expanded): its file and line
    auto relocate = [&](std::string m) {
        const auto at = m.find("line ");
        if (at == std::string::npos) return m;
        std::size_t e = at + 5;
        while (e < m.size() && std::isdigit(static_cast<unsigned char>(m[e]))) ++e;
        if (e == at + 5) return m;
        const long n = std::stol(m.substr(at + 5, e - at - 5));
        std::size_t off = 0;
        for (long k = 1; k < n && off != std::string::npos; ++k) off = o.source.text.find('\n', off) + 1;
        if (off == std::string::npos || off == 0 && n > 1) return m;
        const auto p = o.source.at(off);
        return m.substr(0, at) + fs::path(p.file).filename().string() + ":" + std::to_string(p.line) + m.substr(e);
    };
    for (auto& e : rep.errors) e = relocate(e);
    for (auto& p : rep.properties) p.detail = relocate(p.detail);
    // the specification deployed: generated or placed, else the one written
    const Specification& deployed = rep.synthesis ? rep.synthesis->spec : *o.spec;
    out.set("compiled", true)
        .set("deployed", symbols(deployed, rep.christine_ontologies))
        .set("blocks", blocks(*o.spec, o.source, rep))
        .set("report", report(rep))
        .set("alignments", [&] {
            // (the Christine modules' ontologies too: aligned with the others)
            if (rep.christine_ontologies.empty()) return alignments(deployed, rep);
            Specification with = deployed;
            with.ontologies.insert(with.ontologies.end(), rep.christine_ontologies.begin(), rep.christine_ontologies.end());
            return alignments(with, rep);
        }())
        .set("plantuml", plantuml(*o.spec, rep))
        // the Runs: the compact runs (one transaction a step) by default, every step on request
        .set("lts", rep.compact ? lts(*rep.compact, rep, deployed) : rep.lts ? lts(*rep.lts, rep, deployed) : Value())
        .set("lts_fine", rep.lts ? lts(*rep.lts, rep, deployed) : Value())
        .set("latex", [&]() -> Value {
            if (!rep.latex) return Value();
            const LatexView& L = *rep.latex;
            Value defs = Value::array(), regs = Value::array(), lines = Value::object();
            std::set<long> used;
            auto scan = [&](const std::string& t) {
                for (auto at = t.find("line="); at != std::string::npos; at = t.find("line=", at + 5)) {
                    std::size_t e = at + 5;
                    while (e < t.size() && std::isdigit(static_cast<unsigned char>(t[e]))) ++e;
                    if (e > at + 5) used.insert(std::stol(t.substr(at + 5, e - at - 5)));
                }
            };
            scan(L.system);
            for (const auto& d : L.defs) {
                scan(d.tex);
                defs.push(Value::object().set("name", d.name).set("kind", d.kind).set("component", d.component).set("function", d.function).set("tex", d.tex));
            }
            for (const auto& r : L.registers)
                regs.push(Value::object().set("name", r.name).set("owner", r.owner).set("private_to", r.private_to).set("init", r.init).set("travels", r.travels));
            // a line of the text parsed (injections expanded): its file and line
            for (long n : used) {
                std::size_t off = 0;
                for (long k = 1; k < n && off != std::string::npos; ++k) off = o.source.text.find('\n', off) + 1;
                if (off == std::string::npos) continue;
                const auto pl = o.source.at(off);
                lines.set(std::to_string(n), Value::array().push(pl.file).push(static_cast<long>(pl.line)));
            }
            return Value::object().set("system", L.system).set("defs", defs).set("registers", regs).set("lines", lines);
        }());
    return out.dump();
}

std::string deployed_source(const std::string& path, const Buffers& buffers, const CompileOptions& options) {
    Outlined o = outline_of(path, buffers);
    if (!o.spec) throw std::runtime_error("syntax errors: " + o.json.dump());
    RunOptions ro;
    ro.max_states = options.max_states;
    const Report rep = run(*o.spec, ro);
    std::string text;
    blocks(*o.spec, o.source, rep, &text);
    return text;
}

std::string generate_caf(const std::string& path, const std::string& dir, const Buffers& buffers, const CompileOptions& options) {
    Value out = Value::object();
    Value errors = Value::array();
    Value files = Value::array();
    out.set("dir", dir);
    Outlined o = outline_of(path, buffers);
    if (!o.spec) {
        errors.push("the specification has syntax errors");
        return out.set("files", files).set("certified", false).set("errors", errors).dump();
    }
    RunOptions ro;
    ro.max_states = options.max_states;
    const Report rep = run(*o.spec, ro);
    try {
        if (!rep.deployed) throw std::invalid_argument(rep.errors.empty() ? "the architecture does not deploy" : rep.errors.front());
        for (const auto& f : caf::write(rep, dir)) files.push(f);
    } catch (const std::exception& e) {
        errors.push(e.what());
    }
    return out.set("files", files).set("certified", rep.certified).set("errors", errors).dump();
}

std::string keywords() {
    Value a = Value::array();
    for (const auto& k : keyword_list()) a.push(k);
    return a.dump();
}

}  // namespace spec::ide
