// formallogic -- the driver of the orchestration language: from a
// specification to a deployed, verified, pruned architecture, the runs of the
// users' intents, the properties checked on them, and the certified cost.
// GNU GPL v3 or later (see COPYING).
//
// The readings taken:
//  * an intent is a client (an ambient of its own) invoking service.function
//    once on its own data and waiting for the answer; all the intents run
//    concurrently, and their LTS (a simulation of every interleaving, not an
//    execution) is where the properties are checked;
//  * pathways (after Chondamrongkul & Sun, SCP 2023): `forbid a -> b` and
//    `disable c` prune connections before deployment -- discovery does not
//    choose them, and a direct call over one refuses the composition;
//    `require a -> b` asks that the deployed call graph, from the intents'
//    entry points, use the connection; `leadsto S.f -> T.g` asks that, in
//    every run, each call of S.f is eventually followed by a call of T.g;
//  * properties: `always φ` is AG φ, `possibly φ` is EF φ, `eventually φ`
//    is AF φ, φ a Hennessy-Milner formula on the actions of the LTS;
//  * certification (CerCo's labelling approach) runs only if the program is
//    correct: composed, every contract proven, deadlock-free, the properties
//    and the pathways holding.  The fee is the tariff times the certified
//    bound of the intent's own computation on its data; the bound is checked
//    against the steps measured in the run of that intent alone.
#include <chrono>
#include <algorithm>
#include <cmath>
#include <deque>
#include <functional>
#include <iomanip>
#include <memory>
#include <set>
#include <sstream>

#include "ambient/data.hpp"
#include "ambient/process.hpp"
#include "hml/LTS.h"
#include "hml/semantics.h"
#include "hml/system.h"
#include "mdf/data.hpp"
#include "mdf/safe_math.hpp"
#include "onto/services.hpp"
#include "onto/similarity.hpp"
#include "spec/spec.hpp"
#include "spec/bitprecise.hpp"
#include "spec/machine_ops.hpp"
#include "spec/latex.hpp"
#include "ambient/deadcode.hpp"
#include "spec/bisim.hpp"
#include "spec/symbolic.hpp"
#include "spec/christine.hpp"
#include "spec/declare.hpp"
#include "spec/reducer.hpp"
#include "spec/tbox.hpp"
#include "spec/generate.hpp"
#include "spec/place.hpp"

namespace spec {

namespace A = amb::arch;
namespace S = onto::svc;
using amb::nat;

// ---------------------------------------------------------------- printing

std::string Pathway::to_string() const {
    switch (kind) {
        case Kind::require: return "require " + from + " -> " + to;
        case Kind::forbid: return "forbid " + from + " -> " + to;
        case Kind::disable: return "disable " + to;
        case Kind::leadsto: return "leadsto " + from + " -> " + to;
    }
    return "";
}

std::string Target::to_string() const {
    std::string out;
    for (const auto& p : path.empty() ? std::vector<std::string>{name} : path) {
        const bool plain = !p.empty() && std::all_of(p.begin(), p.end(), [](char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_'; });
        out += (out.empty() ? "" : ".") + (plain ? p : "\"" + p + "\"");
    }
    return out;
}

std::string to_string(const Expr& e) {
    switch (e.kind) {
        case Expr::Kind::number: {
            const double d = e.value.to_double();
            std::ostringstream o;
            o << d;
            return o.str();
        }
        case Expr::Kind::target: return e.target.to_string();
        case Expr::Kind::neg: return "-" + to_string(e.kids[0]);
        case Expr::Kind::binary: return "(" + to_string(e.kids[0]) + " " + e.op + " " + to_string(e.kids[1]) + ")";
        case Expr::Kind::apply: {
            if (e.ext && e.ext->builtin != mdf::Extern::Builtin::none) {
                std::vector<std::string> as;
                for (const auto& k : e.kids) as.push_back(to_string(k));
                return mdf::data::show(*e.ext, as);
            }
            std::string a;
            for (const auto& k : e.kids) a += (a.empty() ? "" : ", ") + to_string(k);
            return e.target.name + "(" + a + ")";
        }
    }
    return "";
}

std::string TypeDecl::to_string() const {
    std::string s = "type " + name + " = ";
    if (ctors.empty()) {
        std::string t;
        for (const auto& x : tuple) t += (t.empty() ? "" : " * ") + x;
        return s + "(" + t + ");";
    }
    for (std::size_t i = 0; i < ctors.size(); ++i) {
        s += (i ? " | " : "") + ctors[i].name;
        if (!ctors[i].payload.empty()) {
            std::string p;
            for (const auto& x : ctors[i].payload) p += (p.empty() ? "" : ", ") + x;
            s += "(" + p + ")";
        }
    }
    return s + ";";
}

std::string to_string(const Cond& c) {
    auto join = [&](const char* op) {
        std::string s;
        for (const auto& k : c.kids) s += (s.empty() ? "" : std::string(" ") + op + " ") + to_string(k);
        return "(" + s + ")";
    };
    switch (c.kind) {
        case Cond::Kind::tt: return "true";
        case Cond::Kind::ff: return "false";
        case Cond::Kind::compare:
            if (c.op == "==" && c.sides.size() == 2 && c.sides[0].kind == Expr::Kind::apply && c.sides[0].ext &&
                c.sides[0].ext->builtin == mdf::Extern::Builtin::test && !c.sides[0].kids.empty())
                return to_string(c.sides[0].kids[0]) + " is " + c.sides[0].ext->tag;
            return to_string(c.sides[0]) + " " + c.op + " " + to_string(c.sides[1]);
        case Cond::Kind::member: {
            // in the language's syntax: [a, b), inf for the infinite bounds
            const auto bound = [](const mdf::absint::Bound& b, bool lo) {
                return b.finite() ? b.value.to_string() : std::string(lo ? "-inf" : "inf");
            };
            const auto& r = c.range;
            return to_string(c.sides[0]) + " in " + (r.lo().open ? "(" : "[") + bound(r.lo(), true) + ", " + bound(r.hi(), false) + (r.hi().open ? ")" : "]");
        }
        case Cond::Kind::negation: {
            const auto k = to_string(c.kids[0]);
            return c.kids[0].kind == Cond::Kind::compare || c.kids[0].kind == Cond::Kind::member ? "!(" + k + ")" : "!" + k;
        }
        case Cond::Kind::conjunction: return join("&&");
        case Cond::Kind::disjunction: return join("||");
    }
    return "";
}

namespace {
Hml act(Hml::Kind k, ActionSpec a, Hml then) { return Hml{k, false, {std::move(a)}, {std::move(then)}}; }
Hml unary(Hml::Kind k, Hml f) { return Hml{k, false, {}, {std::move(f)}}; }
const Hml tt{Hml::Kind::tt, false, {}, {}};
const Hml ff{Hml::Kind::ff, false, {}, {}};
}  // namespace

Hml Pathway::formula() const {
    switch (kind) {
        case Kind::require:
            return unary(Hml::Kind::eventually, act(Hml::Kind::diamond, ActionSpec{ActionSpec::Kind::link, from, to}, tt));
        case Kind::forbid:
            return unary(Hml::Kind::always, act(Hml::Kind::box, ActionSpec{ActionSpec::Kind::link, from, to}, ff));
        case Kind::disable: return unary(Hml::Kind::always, act(Hml::Kind::box, ActionSpec{ActionSpec::Kind::call, to, {}}, ff));
        case Kind::leadsto:
            return unary(Hml::Kind::always,
                         act(Hml::Kind::box, ActionSpec{ActionSpec::Kind::call, from, {}},
                             unary(Hml::Kind::eventually, act(Hml::Kind::diamond, ActionSpec{ActionSpec::Kind::call, to, {}}, tt))));
    }
    return tt;
}

namespace {
bool ident(char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_'; }
/// `needle` occurs in `label` not followed by an identifier character.
bool contains_word(const std::string& label, const std::string& needle) {
    for (auto i = label.find(needle); i != std::string::npos; i = label.find(needle, i + 1)) {
        const auto e = i + needle.size();
        if (e >= label.size() || !ident(label[e])) return true;
    }
    return false;
}
/// "S.f" is named by "S.f", and by the service "S".
bool names(const std::string& endpoint, const std::string& spec) {
    return endpoint == spec || (spec.find('.') == std::string::npos && endpoint.rfind(spec + ".", 0) == 0);
}
/// The endpoint after `prefix` (an identifier with dots) in the label, at each occurrence.
bool occurs(const std::string& label, const std::string& prefix, const std::string& spec) {
    for (auto i = label.find(prefix); i != std::string::npos; i = label.find(prefix, i + 1)) {
        if (i > 0 && ident(label[i - 1])) continue;
        auto e = i + prefix.size();
        while (e < label.size() && (ident(label[e]) || label[e] == '.')) ++e;
        if (names(label.substr(i + prefix.size(), e - i - prefix.size()), spec)) return true;
    }
    return false;
}
}  // namespace

bool ActionSpec::matches(const std::string& label) const {
    switch (kind) {
        case Kind::event: return contains_word(label, "@" + text) || label == text;
        case Kind::call: return occurs(label, "call:", text);
        case Kind::ret: return occurs(label, "ret:", text);
        case Kind::action: return label.find(text) != std::string::npos;
        case Kind::link:
            for (auto i = label.find("@link:"); i != std::string::npos; i = label.find("@link:", i + 1)) {
                const auto arrow = label.find("->", i);
                if (arrow == std::string::npos) break;
                auto e = arrow + 2;
                while (e < label.size() && (ident(label[e]) || label[e] == '.')) ++e;
                if (names(label.substr(i + 6, arrow - i - 6), text) && names(label.substr(arrow + 2, e - arrow - 2), to)) return true;
            }
            return false;
        case Kind::together: {
            // the constituents of the step, each part matched by a distinct one
            std::vector<std::string> cs;
            const auto& sep = constituent_separator();
            std::size_t from = 0;
            for (auto at = label.find(sep); at != std::string::npos; at = label.find(sep, from)) {
                cs.push_back(label.substr(from, at - from));
                from = at + sep.size();
            }
            cs.push_back(label.substr(from));
            if (cs.size() < parts.size()) return false;
            std::vector<char> used(cs.size(), 0);
            std::function<bool(std::size_t)> fit = [&](std::size_t k) {
                if (k == parts.size()) return true;
                for (std::size_t i = 0; i < cs.size(); ++i)
                    if (!used[i] && parts[k].matches(cs[i])) {
                        used[i] = 1;
                        if (fit(k + 1)) return true;
                        used[i] = 0;
                    }
                return false;
            };
            return fit(0);
        }
    }
    return false;
}

std::string ActionSpec::to_string() const {
    switch (kind) {
        case Kind::together: {
            std::string s;
            for (const auto& p : parts) s += (s.empty() ? "" : ", ") + p.to_string();
            return "together(" + s + ")";
        }
        case Kind::event: return "event \"" + text + "\"";
        case Kind::call: return "call " + text;
        case Kind::ret: return "return " + text;
        case Kind::link: return "link " + text + " -> " + to;
        case Kind::action: return "action \"" + text + "\"";
    }
    return "";
}

std::string Hml::to_string() const {
    if (!written.empty()) return written;
    auto acts = [&] {
        if (any) return std::string("-");
        std::string s;
        for (const auto& a : actions) s += (s.empty() ? "" : ", ") + a.to_string();
        return s;
    };
    auto join = [&](const char* op) {
        std::string s = "(";
        for (std::size_t i = 0; i < kids.size(); ++i) s += (i ? std::string(" ") + op + " " : "") + kids[i].to_string();
        return s + ")";
    };
    const std::string neg = complement ? "~ " : "";
    switch (kind) {
        case Kind::tt: return "tt";
        case Kind::ff: return "ff";
        case Kind::data: return "{ " + spec::to_string(data) + " }";
        case Kind::diamond: return any ? "<-> " + kids[0].to_string() : "<" + neg + acts() + "> " + kids[0].to_string();
        case Kind::box: return "[" + neg + acts() + "] " + kids[0].to_string();
        case Kind::var: return name;
        case Kind::mu: return "(mu " + name + ". " + kids[0].to_string() + ")";
        case Kind::nu: return "(nu " + name + ". " + kids[0].to_string() + ")";
        case Kind::declare: {
            std::string a;
            for (const auto& x : args) a += (a.empty() ? "" : ", ") + x.to_string();
            if (count) a += ", " + std::to_string(*count);
            return name + "(" + a + ")";
        }
        case Kind::conjunction: return join("and");
        case Kind::disjunction: return join("or");
        case Kind::always: return "always " + kids[0].to_string();
        case Kind::possibly: return "possibly " + kids[0].to_string();
        case Kind::eventually: return "eventually " + kids[0].to_string();
    }
    return "";
}

std::string DeclareAct::to_string() const {
    return action.to_string() + (where ? " where { " + spec::to_string(*where) + " }" : "");
}

std::string Property::to_string() const { return deadlockfree ? "deadlockfree" : formula.to_string(); }

namespace {

std::string fmt(double d) {
    if (std::isinf(d)) return d > 0 ? "∞" : "-∞";
    std::ostringstream o;
    o << std::setprecision(10) << d;
    return o.str();
}

// ---------------------------------------------------------------- building the architecture

/// The registers of a service's code: its functions' parameters, its locals
/// and records, its location's variables.
struct Names {
    std::map<std::string, std::map<std::string, nat>> locals;          ///< service ↦ name ↦ register
    std::map<std::string, std::map<std::string, S::Record>> records;   ///< service ↦ name ↦ record
    std::map<std::string, std::map<std::string, nat>> variables;       ///< location ↦ name ↦ register
};

struct Scope {
    const Service* service;
    std::map<std::string, S::Param> params;
};

struct Builder {
    const Specification& spec;
    S::ServiceArchitecture* s;
    Names names;
    /// For the data conditions of the properties: the registers of the whole orchestration.
    std::function<std::optional<nat>(const Target&)> global;

    [[noreturn]] static void error(int line, const std::string& what) {
        throw std::invalid_argument((line ? "line " + std::to_string(line) + ": " : std::string()) + what);
    }

    /// A name in the scope: a parameter, a local or record of the service, a variable of its location.
    std::variant<nat, S::Record> lookup(const Scope& sc, const std::string& n, int line) const {
        if (auto it = sc.params.find(n); it != sc.params.end()) {
            if (std::holds_alternative<nat>(it->second)) return std::get<nat>(it->second);
            return std::get<S::Record>(it->second);
        }
        const auto& svc = sc.service->name;
        if (auto it = names.locals.find(svc); it != names.locals.end())
            if (auto jt = it->second.find(n); jt != it->second.end()) return jt->second;
        if (auto it = names.records.find(svc); it != names.records.end())
            if (auto jt = it->second.find(n); jt != it->second.end()) return jt->second;
        if (auto it = names.variables.find(sc.service->location); it != names.variables.end())
            if (auto jt = it->second.find(n); jt != it->second.end()) return jt->second;
        error(line, "unknown variable " + n + " in service " + svc + " (neither a parameter, a local, a record, nor a variable of " +
                        sc.service->location + ")");
    }

    nat reg(const Scope& sc, const Target& t, int line) const {
        if (global) {
            if (auto x = global(t)) return *x;
            error(line, "unknown variable " + t.to_string() +
                            " (write Location.x, Service.x, Service.f.parameter, Service.record.Field, user.result or user.parameter)");
        }
        if (t.path.size() > 2) error(line, t.to_string() + ": a qualified name is only for the data conditions of the properties");
        const auto v = lookup(sc, t.name, line);
        if (!t.field) {
            if (std::holds_alternative<nat>(v)) return std::get<nat>(v);
            error(line, t.name + " is a record: name one of its fields");
        }
        if (std::holds_alternative<nat>(v)) error(line, t.name + " is not a record");
        const auto& r = std::get<S::Record>(v);
        if (auto x = r.field(*t.field)) return *x;
        error(line, "record " + t.name + " (concept " + r.concept_name + ") has no native field \"" + *t.field + "\"");
    }

    mdf::Expr code(const Scope& sc, const Expr& e) const {
        switch (e.kind) {
            case Expr::Kind::number: return mdf::Num(mdf::Number(e.value));
            case Expr::Kind::target: return mdf::Var(reg(sc, e.target, e.line));
            case Expr::Kind::neg: return -code(sc, e.kids[0]);
            case Expr::Kind::binary: {
                mdf::Expr a = code(sc, e.kids[0]), b = code(sc, e.kids[1]);
                switch (e.op) {
                    case '+': return a + b;
                    case '-': return a - b;
                    case '*': return a * b;
                    default: return a / b;
                }
            }
            case Expr::Kind::apply: {
                if ((e.target.name == "old" || e.target.name == "new") && e.kids.size() == 2 && e.kids[0].kind == Expr::Kind::target &&
                    e.kids[1].kind == Expr::Kind::target && e.kids[1].target.path.size() == 2) {
                    // old(x, S.f): the ghost S.f keeps of x at its call (<f>_old_<x>, a local of S);
                    // new(x, S.f): x as S.f's atomic effect left it (<f>_new_<x>)
                    if (!global) error(e.line, "old(" + e.kids[0].target.to_string() + ") only in the data conditions of the properties");
                    std::string san;
                    for (char ch : e.kids[0].target.to_string()) san += (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_') ? ch : '_';
                    Target t;
                    t.name = e.kids[1].target.path[0];
                    t.path = {t.name, e.kids[1].target.path[1] + "_" + e.target.name + "_" + san};
                    t.field = t.path[1];
                    return mdf::Var(reg(sc, t, e.line));
                }
                if (e.target.name == "old" && e.kids.size() == 1 && e.kids[0].kind == Expr::Kind::target) {
                    // old(x): the value of x at the call of the function the condition is about -- kept by
                    // the function in a ghost local (<f>_old_<x>), as the generated code does
                    if (!global) error(e.line, "old(" + e.kids[0].target.to_string() + ") only in the data conditions of the properties");
                    Target t;
                    t.name = "@old:" + e.kids[0].target.to_string();
                    t.path = {t.name};
                    return mdf::Var(reg(sc, t, e.line));
                }
                std::vector<mdf::Expr> args;
                for (const auto& k : e.kids) args.push_back(code(sc, k));
                if (e.ext) return mdf::call(e.ext, std::move(args));
                for (const mdf::Fn f : mdf::all_fns())
                    if (e.target.name == mdf::fn_name(f)) {
                        if (args.size() != static_cast<std::size_t>(mdf::fn_arity(f)))
                            error(e.line, e.target.name + " takes " + std::to_string(mdf::fn_arity(f)) + " argument(s)");
                        return mdf::call(f, std::move(args));
                    }
                error(e.line, "unknown function " + e.target.name + " (calls to services are written `call S.f(...)`)");
            }
        }
        return mdf::Int(0);
    }

    mdf::BExpr cond_code(const Scope& sc, const Cond& c) const {
        switch (c.kind) {
            case Cond::Kind::tt: return mdf::tt();
            case Cond::Kind::ff: return mdf::ff();
            case Cond::Kind::negation: return mdf::Not(cond_code(sc, c.kids[0]));
            case Cond::Kind::conjunction:
            case Cond::Kind::disjunction: {
                mdf::BExpr b = cond_code(sc, c.kids[0]);
                for (std::size_t i = 1; i < c.kids.size(); ++i)
                    b = c.kind == Cond::Kind::conjunction ? (b && cond_code(sc, c.kids[i])) : (b || cond_code(sc, c.kids[i]));
                return b;
            }
            case Cond::Kind::member: return A::in_interval(code(sc, c.sides[0]), c.range);
            case Cond::Kind::compare: {
                mdf::Expr a = code(sc, c.sides[0]), b = code(sc, c.sides[1]);
                if (c.op == "<") return mdf::lt(a, b);
                if (c.op == "<=") return mdf::le(a, b);
                if (c.op == "==") return mdf::eq(a, b);
                if (c.op == "!=") return mdf::ne(a, b);
                if (c.op == ">=") return mdf::ge(a, b);
                return mdf::gt(a, b);
            }
        }
        return mdf::tt();
    }

    /// The kind of numbers a name of the scope holds (spec/machine_ops.hpp), when the data are the
    /// machine's: every operation is then typed as C++ types it
    std::optional<machine::KindOf> kinds(const Scope& sc) const {
        if (!s || !spec.machine_arithmetic) return std::nullopt;
        return machine::KindOf([this, &sc](const Target& t) {
            try {
                return kind(reg(sc, t, 0));
            } catch (const std::exception&) {
                return machine::Kind::exact;  // a record, a name of something else: no number
            }
        });
    }
    machine::Kind kind(nat x) const {
        switch (s->machine(x)) {
            case mdf::Machine::int64: return machine::Kind::int64;
            case mdf::Machine::binary64: return machine::Kind::binary64;
            default: return machine::Kind::exact;
        }
    }
    /// e as the data's semantics computes it (stored into `store`, if any)
    mdf::Expr expr(const Scope& sc, const Expr& e, std::optional<nat> store = std::nullopt) const {
        const auto k = kinds(sc);
        if (!k) return code(sc, e);
        return code(sc, machine::typed(e, *k, store ? std::optional(kind(*store)) : std::nullopt));
    }
    mdf::BExpr cond(const Scope& sc, const Cond& c) const {
        const auto k = kinds(sc);
        return cond_code(sc, k ? machine::typed(c, *k) : c);
    }

    S::Value value(const Scope& sc, const Expr& e) const {
        if (e.kind == Expr::Kind::target && !e.target.field) {
            const auto v = lookup(sc, e.target.name, e.line);
            if (std::holds_alternative<S::Record>(v)) return std::get<S::Record>(v);
        }
        return expr(sc, e);
    }

    S::SStm statements(const Scope& sc, const std::vector<Statement>& ss) const {
        std::vector<S::SStm> out;
        for (const auto& st : ss) {
            S::SStm x = statement(sc, st);
            // (the source line, for the compiled actions: the IDE's LaTeX view)
            x.line = st.line;
            if (x.kind == S::SStm::Kind::plain && x.plain.line == 0) x.plain.line = st.line;
            out.push_back(std::move(x));
        }
        if (out.empty()) return S::stm(A::skip());
        if (out.size() == 1) return out[0];
        return S::seq(std::move(out));
    }

    S::SStm statement(const Scope& sc, const Statement& st) const {
        switch (st.kind) {
            case Statement::Kind::skip: return S::stm(A::skip());
            case Statement::Kind::assign: {
                const nat x = reg(sc, *st.target, st.line);
                A::Stm a = A::assign(x, expr(sc, st.value, x));
                // a verified private function's call: its certified cost, in its arguments
                a.bound = st.bound;
                for (const auto& b : st.bound_args) a.bound_args.push_back(code(sc, b));
                a.bound_reason = st.bound_reason;
                return S::stm(a);
            }
            case Statement::Kind::invoke: {
                std::optional<nat> x;
                if (st.target) x = reg(sc, *st.target, st.line);
                const Invocation& v = *st.invocation;
                if (v.probe) {
                    std::vector<S::Arg> args;
                    for (const auto& [n, e] : v.named) args.push_back(S::Arg{n, value(sc, e)});
                    return S::probe(x, v.function, std::move(args));
                }
                std::vector<S::Value> args;
                for (const auto& e : v.args) args.push_back(value(sc, e));
                return S::call(x, v.service, v.function, std::move(args));
            }
            case Statement::Kind::ite:
                return S::ite(cond(sc, st.cond), statements(sc, st.body), statements(sc, st.otherwise));
            case Statement::Kind::loop: {
                S::SStm l = S::loop(cond(sc, st.cond), statements(sc, st.body));
                l.bound = st.bound;
                for (const auto& a : st.bound_args) l.bound_args.push_back(code(sc, a));
                l.bound_reason = st.bound_reason;
                return l;
            }
            case Statement::Kind::atomic: return S::atomic(statements(sc, st.body));
            case Statement::Kind::ret: error(st.line, "return must be the last statement of a function's body");
        }
        return S::stm(A::skip());
    }

    void build(const std::vector<std::string>& intents) {
        std::map<std::string, onto::Ontology> ontologies;
        for (const auto& o : spec.ontologies) {
            if (ontologies.contains(o.name)) error(0, "ontology \"" + o.name + "\" declared twice");
            ontologies.emplace(o.name, onto::Ontology::parse(o.text));
        }
        s->arithmetic(spec.machine_arithmetic);
        for (const auto& l : spec.locations) {
            s->location(l.name);
            for (const auto& v : l.variables) {
                std::optional<mdf::Number> init;
                if (v.init) init = mdf::Number(*v.init);
                if (!v.init_data.empty()) init = mdf::parse_value(v.init_data);
                names.variables[l.name][v.name] = s->variable(l.name, v.name, init, v.range, v.type, v.exact);
            }
        }
        for (const auto& sv : spec.services) {
            onto::Ontology o;
            if (sv.ontology) {
                auto it = ontologies.find(*sv.ontology);
                if (it == ontologies.end()) error(0, "service " + sv.name + ": unknown ontology \"" + *sv.ontology + "\"");
                o = it->second;
            }
            s->service(sv.name, sv.location, o);
            for (const auto& [n, t] : sv.locals) {
                names.locals[sv.name][n] = s->local(sv.name, n, t);
                if (sv.exact_locals.contains(n)) s->exact_numbers(names.locals[sv.name][n]);
            }
            const bool christine_records = sv.ontology && std::any_of(spec.ontologies.begin(), spec.ontologies.end(), [&](const OntologyDecl& o) {
                return o.name == *sv.ontology && o.from_christine;
            });
            for (const auto& [n, c] : sv.records) {
                const auto r = s->record(sv.name, n, c);
                names.records[sv.name].emplace(n, r);
                if (christine_records)  // a Christine record's numbers: Data.Nat
                    for (const auto& [f, x] : r.fields) s->exact_numbers(x);
            }
        }
        // the functions, once every service is known
        for (const auto& sv : spec.services)
            for (const auto& f : sv.functions) {
                if (!f.has_body) error(f.line, sv.name + "." + f.name + " has no body");
                Scope sc{&sv, {}};
                S::Function fn;
                fn.name = f.name;
                for (const auto& p : f.params) {
                    if (sc.params.contains(p.name)) error(f.line, sv.name + "." + f.name + ": parameter " + p.name + " twice");
                    S::Param param = p.concept_name ? S::Param(s->record(sv.name, f.name + "." + p.name, *p.concept_name))
                                                    : S::Param(s->local(sv.name, f.name + "." + p.name, p.type));
                    sc.params.emplace(p.name, param);
                    fn.params.emplace_back(p.name, param);
                }
                std::vector<Statement> body = f.body;
                if (!body.empty() && body.back().kind == Statement::Kind::ret) {
                    fn.result = expr(sc, body.back().value);
                    body.pop_back();
                }
                fn.result_type = f.result_type;
                fn.body = statements(sc, body);
                for (const auto& c : f.contract) {
                    switch (c.kind) {
                        case ContractItem::Kind::requires_: {
                            auto it = sc.params.find(c.name);
                            if (it == sc.params.end() || !std::holds_alternative<nat>(it->second))
                                error(f.line, sv.name + "." + f.name + ": requires names " + c.name + ", not a scalar parameter");
                            fn.api.input(std::get<nat>(it->second), c.range, c.exact);
                            break;
                        }
                        case ContractItem::Kind::ensures:
                            if (!fn.result) error(f.line, sv.name + "." + f.name + ": ensures, but no result is returned");
                            fn.api.returns(c.range);
                            break;
                        case ContractItem::Kind::bounds: fn.api.bound(reg(sc, Target{c.name, {}}, f.line), c.range); break;
                    }
                }
                s->define(sv.name, std::move(fn));
            }
        for (const auto& w : spec.pathways) {
            if (w.kind == Pathway::Kind::forbid) s->forbid(w.from, w.to);
            if (w.kind == Pathway::Kind::disable) s->disable(w.to);
        }
        for (const auto& i : spec.intents) {
            const FunctionDecl* f = nullptr;
            for (const auto& sv : spec.services)
                for (const auto& g : sv.functions)
                    if (sv.name == i.service && g.name == i.function) f = &g;
            if (!f) error(0, "intent " + i.name + ": no function " + i.service + "." + i.function);
            if (f->params.size() != i.data.size())
                error(0, "intent " + i.name + ": " + std::to_string(i.data.size()) + " value(s) for the " +
                             std::to_string(f->params.size()) + " parameter(s) of " + i.service + "." + i.function);
            for (const auto& p : f->params)
                if (p.concept_name) error(0, "intent " + i.name + ": " + i.service + "." + i.function + " takes a record (" + p.name + ")");
            if (std::find(intents.begin(), intents.end(), i.name) != intents.end()) s->client(i.name, i.service, i.function);
        }
    }
};

amb::Inputs inputs_of(const Specification& spec, const std::vector<std::string>& intents) {
    amb::Inputs in;
    for (const auto& i : spec.intents)
        if (std::find(intents.begin(), intents.end(), i.name) != intents.end()) {
            std::vector<mdf::Number> w;
            for (const auto& q : i.data) w.emplace_back(q);
            in.by_ambient[A::client_ambient(i.name)] = w;
        }
    return in;
}

// ---------------------------------------------------------------- the LTS

struct Graph {
    std::vector<std::vector<std::pair<std::string, std::size_t>>> succ;
    std::shared_ptr<LTS> lts;  ///< the same, for the hml library
    std::vector<const mdf::Store*> stores;  ///< the data of each state
    /// The data condition {c} as a condition on the states (set by the driver).
    std::function<Condition(const Cond&)> atom;
    std::size_t initial = 0;
    std::vector<bool> aborted;
    const std::vector<Equation>* equations = nullptr;  ///< of the specification
    bool polyadic = false;                              ///< with polyadic steps (Poly-DECLARE)
};

template <class G>
Graph graph_of(const G& g) {
    Graph out;
    out.initial = g.initial;
    out.succ.resize(g.states.size());
    for (const auto& r : g.lts.R) out.succ[r.src].emplace_back(r.label, r.dst);
    for (auto& v : out.succ) std::sort(v.begin(), v.end());
    out.aborted.resize(g.states.size());
    for (std::size_t q = 0; q < g.states.size(); ++q) out.aborted[q] = amb::is_aborted(g.states[q]->term);
    for (const auto& st : g.states) out.stores.push_back(&st->store);
    out.lts = std::make_shared<LTS>(g.lts.R);
    for (std::size_t q = 0; q < g.states.size(); ++q) out.lts->Q.insert(q);  // isolated states too
    return out;
}

/// The variables a step writes ({X:=…}) and those its tests read ([…]).
std::pair<std::set<std::string>, std::set<std::string>> effects(const std::string& label) {
    std::set<std::string> w, r;
    for (auto at = label.find('{'); at != std::string::npos; at = label.find('{', at + 1)) {
        const auto e = label.find(":=", at);
        const auto close = label.find('}', at);
        if (e != std::string::npos && e < close) w.insert(label.substr(at + 1, e - at - 1));
    }
    for (auto at = label.find('['); at != std::string::npos; at = label.find('[', at + 1)) {
        const auto close = label.find(']', at);
        if (close == std::string::npos) break;
        const std::string guard = label.substr(at + 1, close - at - 1);
        for (std::size_t i = 0; i < guard.size();) {
            if (std::isalpha(static_cast<unsigned char>(guard[i])) || guard[i] == '_') {
                std::size_t j = i;
                while (j < guard.size() && (std::isalnum(static_cast<unsigned char>(guard[j])) || guard[j] == '_' || guard[j] == '.' || guard[j] == '#')) ++j;
                const std::string name = guard.substr(i, j - i);
                if (name.find('.') != std::string::npos) r.insert(name);
                i = j;
            } else {
                ++i;
            }
        }
    }
    return {w, r};
}

/// The calls of a step ("S.f" of each call:S.f).
std::vector<std::string> calls_of(const std::string& label) {
    std::vector<std::string> out;
    for (auto at = label.find("call:"); at != std::string::npos; at = label.find("call:", at + 1)) {
        auto e = at + 5;
        while (e < label.size() && (ident(label[e]) || label[e] == '.')) ++e;
        out.push_back(label.substr(at + 5, e - at - 5));
    }
    return out;
}

/// Poly-DECLARE: two steps enabled together that commute -- each, then the other, reaches the same
/// configuration both ways -- happen together: a polyadic step, labelled by both, is added.  Two
/// steps enabled together that do not commute and touch the same variable (one writes what the
/// other writes or tests) are a race.
void add_polyadic(Graph& g, ConcurrencyReport& rep) {
    rep.polyadic = true;
    std::set<std::string> together, races;
    const std::size_t n = g.succ.size();
    std::vector<std::vector<std::pair<std::string, std::size_t>>> added(n);
    for (std::size_t s = 0; s < n; ++s) {
        const auto& out = g.succ[s];
        for (std::size_t i = 0; i < out.size(); ++i)
            for (std::size_t j = i + 1; j < out.size(); ++j) {
                const auto& [l1, s1] = out[i];
                const auto& [l2, s2] = out[j];
                if (l1 == l2 || s1 == s2) continue;
                std::optional<std::size_t> t;
                for (const auto& [m, d] : g.succ[s1])
                    if (m == l2)
                        for (const auto& [m2, d2] : g.succ[s2])
                            if (m2 == l1 && d2 == d) t = d;
                if (t) {
                    added[s].emplace_back(l1 < l2 ? l1 + constituent_separator() + l2 : l2 + constituent_separator() + l1, *t);
                    for (const auto& a : calls_of(l1))
                        for (const auto& b : calls_of(l2)) together.insert(a < b ? a + " ‖ " + b : b + " ‖ " + a);
                    continue;
                }
                const auto [w1, r1] = effects(l1);
                const auto [w2, r2] = effects(l2);
                // two calls of the same function compete: the component serves one at a time, in
                // either order -- a race on the order, not on the data
                const auto c1 = calls_of(l1), c2 = calls_of(l2);
                const bool compete = !c1.empty() && c1 == c2;
                auto note = [&](const std::string& v, const std::string& a, const std::string& b) {
                    races.insert(v + (compete ? " (competing calls of " + c1[0] + ", served one at a time)" : "") + ": " + a + "  /  " + b);
                };
                for (const auto& v : w1)
                    if (w2.contains(v) || r2.contains(v)) note(v, l1, l2);
                for (const auto& v : w2)
                    if (r1.contains(v)) note(v, l2, l1);
            }
    }
    for (std::size_t s = 0; s < n; ++s) {
        rep.steps += added[s].size();
        for (auto& x : added[s]) g.succ[s].push_back(std::move(x));
        std::sort(g.succ[s].begin(), g.succ[s].end());
    }
    std::unordered_set<Rel> rels;
    for (std::size_t s = 0; s < n; ++s)
        for (const auto& [l, d] : g.succ[s]) rels.insert(Rel(s, l, d));
    g.lts = std::make_shared<LTS>(rels);
    for (std::size_t q = 0; q < n; ++q) g.lts->Q.insert(q);
    rep.together.assign(together.begin(), together.end());
    // one race per variable and pair of steps without their values
    std::map<std::string, std::string> per;
    for (const auto& r : races) per.emplace(r.substr(0, r.find_first_of(" :")), r);
    for (const auto& [v, r] : per) rep.races.push_back(r);
}

bool matches(const Hml& h, const std::string& label) {
    if (h.any) return true;
    for (const auto& a : h.actions)
        if (a.matches(label)) return true;
    return false;
}

// ---------------------------------------------------------------- HML, by the hml library
//
// A formula is turned into a system of HML equations (hml/system.h): each path
// modality becomes the equation of the hml library's pattern -- always φ is
// inv (max X. φ ∧ [-]X), possibly φ is pos (min X. φ ∨ <->X), eventually φ is
// even (min X. φ ∨ (<->tt ∧ [-]X)) --, inner modalities first, so that an
// equation refers to the earlier ones by their variables; the formula itself
// is the last equation.  The library solves the equations in order
// (solve_equations, which also solves mutually recursive systems).
//
// The modalities' action sets are the library's activities: each action of
// the specification (an event, a call of S or S.f, a return, a link A -> B,
// an action mentioning a text) is an Activity, a property of the labels.

Activity activity(const Hml& h) {
    std::vector<Activity> as;
    for (const auto& a : h.actions) as.emplace_back(a.to_string(), [a](const std::string& l) { return a.matches(l); });
    Activity in = as.size() == 1 ? as[0] : Activity::any_of(as);
    if (!h.complement) return in;
    return Activity("~ " + in.name, [in](const std::string& l) { return !in(l); });
}

// ---------------------------------------------------------------- Declare on the runs of the orchestration
//
// A Declare clause holds at a state when every run from there satisfies it:
// the clause's graph (Declare → LTLf → HML by T → progression, over the steps
// that occur in this LTS: which of the clause's activities a step is, and
// which of its data conditions hold after it) becomes a system of mutually
// recursive HML equations, two per state d of the graph:
//   S_d (ν) = (<->tt ∨ acc_d) ∧ ∧_steps [a](¬v ∨ S_δ(d,a,v))   never violated, ending accepted
//   L_d (μ) = acc_d ∨ (<->tt ∧ ∧_steps [a](¬v ∨ L_δ(d,a,v)))    eventually accepted (liveness)
// (a step leaving the graph -- pruned: no acceptance reachable -- is ff).

struct DeclareModel {
    declare::Graph graph;
    std::vector<Activity> step;     ///< per letter: the labels that are exactly its activities
    std::vector<Condition> is, isnt;  ///< per letter: its data valuation holds / does not hold after the step
    std::function<std::size_t(const std::string&, std::size_t)> letter_of;  ///< (label, target) ↦ letter, or SIZE_MAX
};

DeclareModel declare_model(const Graph& g, const Hml& clause) {
    declare::Env env;
    env.polyadic = g.polyadic;
    const Hml e = declare::expand(clause, env);
    auto al = std::make_shared<declare::Alphabet>(declare::alphabet(e, env));
    std::vector<Condition> conds;
    for (const auto& c : al->conditions) conds.push_back(g.atom(c));
    auto matched = [al](const std::string& l) {
        std::vector<char> m;
        for (const auto& a : al->activities) m.push_back(a.matches(l));
        return m;
    };
    auto valuation = [conds](std::size_t q) {
        std::vector<char> v;
        for (const auto& c : conds) v.push_back(c(q));
        return v;
    };
    // the steps that occur
    std::vector<declare::Letter> letters;
    std::map<std::pair<std::vector<char>, std::vector<char>>, std::size_t> index;
    for (std::size_t q = 0; q < g.succ.size(); ++q)
        for (const auto& [l, d] : g.succ[q]) {
            auto key = std::make_pair(matched(l), valuation(d));
            if (index.emplace(key, letters.size()).second) {
                declare::Letter x;
                x.label = l;
                x.matched = key.first;
                x.valuation = key.second;
                letters.push_back(std::move(x));
            }
        }
    DeclareModel m;
    m.graph = declare::build(e, env, *al, letters);
    for (const auto& x : m.graph.letters) {
        const auto want = x.matched;
        m.step.emplace_back(x.to_string(), [matched, want](const std::string& l) { return matched(l) == want; });
        const auto val = x.valuation;
        m.is.push_back(Condition{"data " + x.to_string(), [valuation, val](size_t q) { return valuation(q) == val; }});
        m.isnt.push_back(Condition{"not data " + x.to_string(), [valuation, val](size_t q) { return valuation(q) != val; }});
    }
    auto idx = std::make_shared<std::map<std::pair<std::vector<char>, std::vector<char>>, std::size_t>>(std::move(index));
    m.letter_of = [idx, matched, valuation](const std::string& l, std::size_t d) {
        auto it = idx->find({matched(l), valuation(d)});
        return it == idx->end() ? SIZE_MAX : it->second;
    };
    return m;
}

hml_formula translate(const Graph& g, const Hml& h, std::vector<System>& eqs);

hml_formula translate_declare(const Graph& g, const Hml& h, std::vector<System>& eqs) {
    const DeclareModel m = declare_model(g, h);
    const auto& dg = m.graph;
    if (dg.empty()) return hml_formula::FALSEHOOD();  // unsatisfiable
    const std::size_t n = dg.states.size(), base = eqs.size();
    eqs.resize(base + 2 * n);
    const hml_formula tt{};
    auto body = [&](std::size_t d, bool safety) {
        hml_formula steps = tt;
        std::map<std::size_t, std::size_t> next;  // letter ↦ state
        for (const auto& [l, e] : dg.edges[d]) next[l] = e;
        for (std::size_t i = 0; i < m.step.size(); ++i) {
            if (dg.states[d] == "<start>") break;
            auto it = next.find(i);
            const hml_formula then = it == next.end() ? hml_formula::FALSEHOOD() : hml_formula::REC(base + (safety ? 0 : n) + it->second);
            steps = hml_formula::AND(steps, hml_formula::LBOX(m.step[i], hml_formula::OR(hml_formula::ATOM(m.isnt[i]), then)));
        }
        const hml_formula acc = dg.accepting[d] ? tt : hml_formula::FALSEHOOD();
        const hml_formula more = hml_formula::LDIAM(Act(true), tt);
        return safety ? hml_formula::AND(hml_formula::OR(more, acc), steps) : hml_formula::OR(acc, hml_formula::AND(more, steps));
    };
    for (std::size_t d = 0; d < n; ++d) {
        eqs[base + d] = {Sol_MAX, body(d, true)};
        eqs[base + n + d] = {Sol_MIN, body(d, false)};
    }
    if (dg.states[dg.initial] == "<start>") {  // the data of the first configuration chooses the state
        hml_formula out = hml_formula::FALSEHOOD();
        for (const auto& [l, d] : dg.edges[dg.initial])
            out = hml_formula::OR(out, hml_formula::AND(hml_formula::ATOM(m.is[l]),
                                                        hml_formula::AND(hml_formula::REC(base + d), hml_formula::REC(base + n + d))));
        return out;
    }
    return hml_formula::AND(hml_formula::REC(base + dg.initial), hml_formula::REC(base + n + dg.initial));
}

/// The index of each equation of the specification in the system.
std::map<std::string, std::size_t> equation_index(const Graph& g) {
    std::map<std::string, std::size_t> out;
    if (g.equations)
        for (std::size_t i = 0; i < g.equations->size(); ++i) out[(*g.equations)[i].name] = i;
    return out;
}

hml_formula translate(const Graph& g, const Hml& h, std::vector<System>& eqs) {
    switch (h.kind) {
        case Hml::Kind::var: {
            const auto ix = equation_index(g);
            auto it = ix.find(h.name);
            if (it == ix.end()) throw std::invalid_argument("unknown variable " + h.name + " (not defined by an equation)");
            return hml_formula::REC(it->second);
        }
        case Hml::Kind::declare: return translate_declare(g, h, eqs);
        case Hml::Kind::mu:
        case Hml::Kind::nu: throw std::invalid_argument("internal binder in a property");
        case Hml::Kind::tt: return hml_formula{};
        case Hml::Kind::ff: return hml_formula::FALSEHOOD();
        case Hml::Kind::data: return hml_formula::ATOM(g.atom(h.data));
        case Hml::Kind::diamond:
        case Hml::Kind::box: {
            const strings acts = h.any ? strings(Act(true)) : strings(activity(h));
            const hml_formula k = translate(g, h.kids[0], eqs);
            return h.kind == Hml::Kind::diamond ? hml_formula::LDIAM(acts, k) : hml_formula::LBOX(acts, k);
        }
        case Hml::Kind::conjunction:
        case Hml::Kind::disjunction: {
            hml_formula out = translate(g, h.kids[0], eqs);
            for (std::size_t i = 1; i < h.kids.size(); ++i)
                out = h.kind == Hml::Kind::conjunction ? hml_formula::AND(out, translate(g, h.kids[i], eqs))
                                                       : hml_formula::OR(out, translate(g, h.kids[i], eqs));
            return out;
        }
        case Hml::Kind::always:
        case Hml::Kind::possibly:
        case Hml::Kind::eventually: {
            const hml_formula k = translate(g, h.kids[0], eqs);
            const std::size_t i = eqs.size();
            eqs.push_back(h.kind == Hml::Kind::always ? inv(i, k) : h.kind == Hml::Kind::possibly ? pos(i, k) : even(i, k));
            return hml_formula::REC(i);
        }
    }
    return hml_formula{};
}

/// The states satisfying h: the solution of its system of equations.
std::vector<bool> sat(const Graph& g, const Hml& h) {
    // the equations of the specification first (the outermost), then those of h
    const std::size_t k = g.equations ? g.equations->size() : 0;
    std::vector<System> eqs(k);
    for (std::size_t i = 0; i < k; ++i) {
        const auto& e = (*g.equations)[i];
        hml_formula f = translate(g, e.body, eqs);
        eqs[i] = {e.least ? Sol_MIN : Sol_MAX, std::move(f)};
    }
    const hml_formula top = translate(g, h, eqs);
    eqs.push_back({Sol_MIN, top});  // no variable of its own: the formula, over the solved equations
    const ResultSet holds = solve_equations(eqs, *g.lts).back();
    std::vector<bool> out(g.succ.size(), false);
    for (const std::size_t q : holds) out[q] = true;
    return out;
}

/// The shortest trace from `start` to a state where `stop` holds, via states where `through` holds.
std::optional<std::vector<std::pair<std::string, std::size_t>>> trace_to(const Graph& g, std::size_t start,
                                                                         const std::function<bool(std::size_t)>& stop,
                                                                         const std::function<bool(std::size_t)>& through) {
    std::vector<long> parent(g.succ.size(), -2);
    std::vector<std::string> by(g.succ.size());
    std::deque<std::size_t> q{start};
    parent[start] = -1;
    while (!q.empty()) {
        const auto s = q.front();
        q.pop_front();
        if (stop(s)) {
            std::vector<std::pair<std::string, std::size_t>> t;
            for (long k = static_cast<long>(s); parent[k] >= 0; k = parent[k]) t.emplace_back(by[k], static_cast<std::size_t>(k));
            std::reverse(t.begin(), t.end());
            return t;
        }
        if (!through(s)) continue;
        for (const auto& [l, d] : g.succ[s])
            if (parent[d] == -2) {
                parent[d] = static_cast<long>(s);
                by[d] = l;
                q.push_back(d);
            }
    }
    return std::nullopt;
}

std::string show_trace(const std::vector<std::pair<std::string, std::size_t>>& t) {
    std::string s;
    const std::size_t from = t.size() > 12 ? t.size() - 12 : 0;
    if (from) s = "… (" + std::to_string(from) + " steps) ";
    for (std::size_t i = from; i < t.size(); ++i) s += (i > from ? " · " : "") + t[i].first;
    return t.empty() ? "(here)" : s;
}

/// Why h fails at q: a counterexample, following the formula.
/// A run from q that violates the clause: in the product of the LTS and the clause's graph.
std::string explain_declare(const Graph& g, const Hml& h, std::size_t q0) {
    const DeclareModel m = declare_model(g, h);
    const auto& dg = m.graph;
    if (dg.empty()) return h.to_string() + " is unsatisfiable";
    using Node = std::pair<std::size_t, std::size_t>;  // (LTS state, graph state)
    std::map<Node, std::pair<Node, std::string>> parent;
    auto trace = [&](Node n) {
        std::vector<std::pair<std::string, std::size_t>> t;
        while (parent.contains(n) && parent.at(n).first != n) {
            t.emplace_back(parent.at(n).second, n.first);
            n = parent.at(n).first;
        }
        std::reverse(t.begin(), t.end());
        return show_trace(t);
    };
    std::deque<Node> todo;
    auto start = [&](std::size_t d) {
        Node n{q0, d};
        parent[n] = {n, ""};
        todo.push_back(n);
    };
    if (dg.states[dg.initial] == "<start>") {
        bool any = false;
        for (const auto& [l, d] : dg.edges[dg.initial])
            if (m.is[l](q0)) {
                start(d);
                any = true;
            }
        if (!any) return "the first configuration already violates " + h.to_string();
    } else {
        start(dg.initial);
    }
    while (!todo.empty()) {
        const Node n = todo.front();
        todo.pop_front();
        const auto [q, d] = n;
        if (g.succ[q].empty() && !dg.accepting[d]) return "a run ends with " + h.to_string() + " unsatisfied: " + trace(n);
        for (const auto& [l, q2] : g.succ[q]) {
            const std::size_t letter = m.letter_of(l, q2);
            std::optional<std::size_t> d2;
            for (const auto& [x, e] : dg.edges[d])
                if (x == letter) d2 = e;
            if (!d2) return "violated after " + trace(n) + ", then " + l;
            const Node n2{q2, *d2};
            if (!parent.contains(n2)) {
                parent[n2] = {n, l};
                todo.push_back(n2);
            }
        }
    }
    return "a cycle never satisfies " + h.to_string();
}

std::string explain(const Graph& g, const Hml& h, std::size_t q) {
    auto all = [](std::size_t) { return true; };
    switch (h.kind) {
        case Hml::Kind::declare: return explain_declare(g, h, q);
        case Hml::Kind::always: {
            const auto k = sat(g, h.kids[0]);
            const auto t = trace_to(g, q, [&](std::size_t r) { return !k[r]; }, all);
            if (!t) return "";
            const std::size_t r = t->empty() ? q : t->back().second;
            const std::string more = explain(g, h.kids[0], r);
            return "after " + show_trace(*t) + (more.empty() ? "" : ", " + more);
        }
        case Hml::Kind::box: {
            const auto k = sat(g, h.kids[0]);
            for (const auto& [l, d] : g.succ[q])
                if (matches(h, l) && !k[d]) {
                    const std::string more = explain(g, h.kids[0], d);
                    return "then " + l + (more.empty() ? "" : ", " + more);
                }
            return "";
        }
        case Hml::Kind::eventually: {
            const auto k = sat(g, h.kids[0]);
            const auto t = trace_to(g, q, [&](std::size_t r) { return g.succ[r].empty() && !k[r]; }, [&](std::size_t r) { return !k[r]; });
            return t ? "a run ends without " + h.kids[0].to_string() + ": " + show_trace(*t)
                     : "a cycle avoids " + h.kids[0].to_string() + " forever";
        }
        case Hml::Kind::possibly: return "no reachable state satisfies " + h.kids[0].to_string();
        case Hml::Kind::diamond: return "no " + h.to_string().substr(0, h.to_string().find('>') + 1) + " step here";
        case Hml::Kind::conjunction: {
            for (const auto& k : h.kids)
                if (!sat(g, k)[q]) return explain(g, k, q);
            return "";
        }
        default: return "";
    }
}

PropertyResult check(const Graph& g, const std::string& name, const Hml& f) {
    PropertyResult r{name, f.to_string(), sat(g, f)[g.initial], ""};
    if (!r.holds) r.detail = explain(g, f, g.initial);
    return r;
}

/// check, reporting a wrong data condition as the property's failure.
PropertyResult checked(const Graph& g, const std::string& name, const Hml& f) {
    try {
        return check(g, name, f);
    } catch (const std::exception& e) {
        return PropertyResult{name, f.to_string(), false, e.what()};
    }
}

/// Longest and shortest runs from the initial state to a final one (the LTS of one intent is acyclic).
/// The runs as the IDE draws them: the verified LTS with its chains of plain steps merged -- a state
/// with one step in and one out, both steps of one location (no call, return, request or messenger),
/// is not a choice point of anything: merging it keeps the branching structure (branching
/// bisimilar), the properties' states and steps carried over
std::shared_ptr<const LtsExport> compress(const LtsExport& L) {
    const std::size_t n = L.stores.size();
    std::vector<std::vector<std::size_t>> in(n), out(n);
    for (std::size_t i = 0; i < L.edges.size(); ++i) {
        out[L.edges[i].src].push_back(i);
        in[L.edges[i].dst].push_back(i);
    }
    auto plain = [&](const LtsExport::Edge& e) { return e.kind == "step"; };
    std::vector<bool> gone(n, false);
    for (std::size_t q = 0; q < n; ++q)
        if (q != L.initial && !L.final[q] && !L.aborted[q] && in[q].size() == 1 && out[q].size() == 1) {
            const auto& a = L.edges[in[q][0]];
            const auto& b = L.edges[out[q][0]];
            gone[q] = plain(a) && plain(b) && a.location == b.location && a.src != q && b.dst != q;
        }
    auto res = std::make_shared<LtsExport>();
    res->registers = L.registers;
    std::vector<long> id(n, -1);
    for (std::size_t q = 0; q < n; ++q)
        if (!gone[q]) {
            id[q] = static_cast<long>(res->stores.size());
            res->stores.push_back(L.stores[q]);
            res->aborted.push_back(L.aborted[q]);
            res->final.push_back(L.final[q]);
        }
    res->initial = static_cast<std::size_t>(id[L.initial]);
    std::vector<std::vector<std::size_t>> merged;  // new edge -> the old ones
    for (std::size_t i = 0; i < L.edges.size(); ++i) {
        const auto& e = L.edges[i];
        if (gone[e.src]) continue;  // (inside a chain: taken with its head)
        LtsExport::Edge m = e;
        std::vector<std::size_t> olds{i};
        std::size_t d = e.dst;
        while (gone[d]) {
            const auto& f = L.edges[out[d][0]];
            const std::string lb = f.label.substr(f.label.find(": ") == std::string::npos ? 0 : f.label.find(": ") + 2);
            m.label += " · " + lb;
            m.weight += f.weight;
            m.reads.insert(m.reads.end(), f.reads.begin(), f.reads.end());
            m.writes.insert(m.writes.end(), f.writes.begin(), f.writes.end());
            olds.push_back(out[d][0]);
            d = f.dst;
        }
        m.src = static_cast<std::size_t>(id[e.src]);
        m.dst = static_cast<std::size_t>(id[d]);
        res->edges.push_back(std::move(m));
        merged.push_back(std::move(olds));
    }
    std::vector<long> edge_of(L.edges.size(), -1);
    for (std::size_t k = 0; k < merged.size(); ++k)
        for (std::size_t i : merged[k]) edge_of[i] = static_cast<long>(k);
    auto states = [&](const std::map<std::string, std::vector<std::size_t>>& m) {
        std::map<std::string, std::vector<std::size_t>> r;
        for (const auto& [k, v] : m)
            for (std::size_t q : v)
                if (id[q] >= 0) r[k].push_back(static_cast<std::size_t>(id[q]));
        return r;
    };
    auto edges = [&](const std::map<std::string, std::vector<std::size_t>>& m) {
        std::map<std::string, std::vector<std::size_t>> r;
        for (const auto& [k, v] : m) {
            std::set<std::size_t> s;
            for (std::size_t i : v)
                if (edge_of[i] >= 0) s.insert(static_cast<std::size_t>(edge_of[i]));
            r[k].assign(s.begin(), s.end());
        }
        return r;
    };
    res->property_states = states(L.property_states);
    res->pathway_states = states(L.pathway_states);
    res->property_edges = edges(L.property_edges);
    res->pathway_edges = edges(L.pathway_edges);
    return res;
}

/// The reduction of the LTS: the registers private to one component (a single process), carried by no
/// messenger and named by no property or pathway (they stay visible to the logic)
amb::Options reduction_of(const Specification& spec, const amb::RegisterTable& regs) {
    std::string formulas;
    for (const auto& p : spec.properties) formulas += " " + p.formula.to_string();
    for (const auto& w : spec.pathways) formulas += " " + w.to_string();
    amb::Options o;
    o.observed = formulas;
    o.private_registers.assign(regs.size(), false);
    for (std::size_t x = 0; x < regs.size(); ++x) {
        const amb::Register& r = regs[x];
        // a component's own registers, and a messenger's payload (one messenger per call site, and its
        // caller serves one invocation at a time: written before it leaves, read after it arrives)
        if (r.private_to.empty() && !r.travels) continue;
        const std::string last = r.name.substr(r.name.rfind('.') == std::string::npos ? 0 : r.name.rfind('.') + 1);
        if (formulas.find(r.name) != std::string::npos || formulas.find(last) != std::string::npos) continue;
        o.private_registers[x] = true;
    }
    // the location variables: each access is made holding its lock (the compiler's), so a held lock
    // makes its variable private to the holder -- unless a formula reads it
    for (std::size_t x = 0; x < regs.size(); ++x) {
        const amb::Register& r = regs[x];
        if (!r.private_to.empty() || r.travels || o.private_registers[x]) continue;
        bool location = false;
        for (const auto& l : spec.locations) location = location || r.owner == l.name;
        const std::string last = r.name.substr(r.name.rfind('.') == std::string::npos ? 0 : r.name.rfind('.') + 1);
        if (!location || formulas.find(r.name) != std::string::npos || formulas.find(last) != std::string::npos) continue;
        o.lock_of["unlock:" + r.name] = x;
    }
    return o;
}

/// A step's cost: 1, plus the steps of the verified private functions it called ({cost +N})
long step_weight(const std::string& label) {
    long w = 1;
    for (auto at = label.find("{cost +"); at != std::string::npos; at = label.find("{cost +", at + 1)) w += std::stol(label.substr(at + 7));
    return w;
}

/// A step's messages: 1 if a messenger enters a location (a request, or a reply, delivered), else 0.
/// Their ambients are rq#k and rt#k (architecture.cpp, compile_call); the label is "[where: ]rq#k in L …".
long message_weight(const std::string& label) {
    const auto at = label.find(" in ");
    if (at == std::string::npos) return 0;
    const auto start = label.rfind(": ", at);
    const std::string mover = label.substr(start == std::string::npos ? 0 : start + 2, at - (start == std::string::npos ? 0 : start + 2));
    if (mover.size() < 4 || (mover.rfind("rq#", 0) != 0 && mover.rfind("rt#", 0) != 0)) return 0;
    return std::all_of(mover.begin() + 3, mover.end(), [](char ch) { return std::isdigit(static_cast<unsigned char>(ch)); }) ? 1 : 0;
}

std::pair<std::size_t, std::size_t> run_lengths(const Graph& g, long (*weight)(const std::string&) = step_weight) {
    const std::size_t n = g.succ.size();
    std::vector<long> lo(n, -1), hi(n, -1);
    std::vector<int> mark(n, 0);
    std::function<void(std::size_t)> go = [&](std::size_t q) {
        if (mark[q] == 2) return;
        if (mark[q] == 1) throw std::runtime_error("the run of the intent has a cycle: no step count");
        mark[q] = 1;
        if (g.succ[q].empty()) {
            lo[q] = hi[q] = 0;
        } else {
            long a = 1L << 60, b = 0;
            for (const auto& [l, d] : g.succ[q]) {
                go(d);
                const long w = weight(l);
                a = std::min(a, lo[d] + w);
                b = std::max(b, hi[d] + w);
            }
            lo[q] = a;
            hi[q] = b;
        }
        mark[q] = 2;
    };
    go(g.initial);
    return {static_cast<std::size_t>(lo[g.initial]), static_cast<std::size_t>(hi[g.initial])};
}

}  // namespace

// ---------------------------------------------------------------- the report

std::string Report::to_string() const {
    std::ostringstream o;
    o << "architecture " << architecture << "\n";
    if (!christine.empty()) {
        o << "\n== Christine, compiled into the services (private functions)\n";
        for (const auto& f : christine) {
            o << "  " << f.service << ": " << f.name << " : " << f.type << (f.theorem ? "   (a theorem: returns 1)" : "") << "\n";
            o << "      called from";
            for (const auto& c : f.called_from) o << " " << c;
            o << "\n      certified: at most " << f.cost << " blocks   " << f.big_o << "\n";
            for (const auto& n : f.notes) o << "      note: " << n << "\n";
        }
    }
    if (!dead_code.empty()) {
        o << "\n== dead code, relative to the clients' API (removed from the deployed specification)\n";
        for (const auto& d : dead_code) o << "  " << d << "\n";
    }
    if (placement) o << "\n== placement of the activities (the hub ontology of the rules, aligned with the services)\n"
                      << placement->to_string(placement->spec);
    if (synthesis) {
        o << "\n== generated code (While, from the requirements)\n";
        for (const auto& d : synthesis->decisions) o << "  " << d.to_string(synthesis->spec) << "\n";
        for (const auto& f : synthesis->failures) o << "  FAILED: " << f.to_string(synthesis->spec) << "\n";
        // the locations created or completed from the requirements
        for (const auto& l : synthesis->spec.locations)
            if (std::any_of(synthesis->decisions.begin(), synthesis->decisions.end(), [&](const gen::Decision& d) {
                    return (d.kind == gen::Decision::Kind::created_location || d.kind == gen::Decision::Kind::created_variable) && d.target &&
                           d.target->name == l.name;
                }))
                o << "\n" << gen::print(l);
        std::set<std::size_t> shown;
        for (const auto& g : synthesis->generated)
            if (shown.insert(g.service).second) o << "\n" << gen::print(g.owner(synthesis->spec));
    }
    if (tbox.present) {
        o << "\n== TBox (finite models of at most " << tbox.bound << " individuals)\n";
        o << "  " << tbox.axioms << " axioms, " << tbox.implicit << " from the ontologies' fields\n";
        for (const auto& e : tbox.errors) o << "  error: " << e << "\n";
        if (tbox.errors.empty()) o << "  consistent: " << (tbox.consistent ? "yes" : "NO model") << "\n";
        for (const auto& u : tbox.unsatisfiable) o << "  unsatisfiable: \"" << u << "\"\n";
        for (const auto& [t, h] : tbox.entailments) o << "  entails " << t << ": " << (h ? "yes" : "NO") << "\n";
        for (const auto& [c, m] : tbox.models) o << "  witness of " << c << ": " << m << "\n";
        if (tbox.proofs) o << "  every \"no model\" above: " << tbox.proofs << " LRAT proofs checked (" << tbox.lemmas << " lemmas)\n";
    }
    if (!generated.empty()) {
        o << "\n== graphs of the specification (Declare → LTLf → HML → graph)\n";
        for (const auto& gm : generated) {
            o << "  " << gm.source << ": " << gm.formula << "\n";
            if (!gm.error.empty()) {
                o << "    error: " << gm.error << "\n";
                continue;
            }
            if (!gm.states) {
                o << "    unsatisfiable: no accepted trace\n";
                continue;
            }
            o << "    " << gm.states << " states (" << gm.accepting << " accepting, " << gm.pruned << " pruned), " << gm.edges
              << " edges over " << gm.letters << " steps\n";
            for (const auto& t : gm.traces) o << "    trace: " << t << "\n";
        }
    }
    if (!pruned.empty()) {
        o << "\n== pruned connections\n";
        for (const auto& p : pruned) o << "  " << p << "\n";
    }
    if (!requirements_together.empty()) {
        o << "\n== the requirements together (Reducer)\n";
        std::istringstream lines(requirements_together);
        for (std::string l; std::getline(lines, l);) o << "  " << l << "\n";
    }
    if (!discoveries.empty()) {
        o << "\n== probes, resolved at deployment\n";
        for (const auto& d : discoveries) o << d << "\n";
    }
    if (!alignments.empty()) {
        o << "\n== directed alignments (caller -> callee)\n";
        for (const auto& a : alignments) o << "  " << a << "\n";
    }
    o << "\n== verification\n";
    o << "  composed: " << (composed ? "yes" : "no") << "\n";
    o << "  contracts: " << (verified ? "all proven" : "NOT all proven") << "\n";
    for (const auto& u : unproven) o << "    unproven: " << u << "\n";
    for (const auto& u : bitprecise) o << "    " << u << "\n";
    o << "  deadlock-free: " << (deadlock_free ? "yes" : "no") << "\n";
    if (states) {
        o << "  runs of the intents: " << states << " states, " << transitions << " transitions";
        if (aborted) o << ", " << aborted << " aborted";
        o << "\n";
    }
    for (const auto& r : races) o << "  RACE -- " << r << "\n";
    if (parametric_states)
        o << "  for every value of the clients' parameters (parametric runs): " << parametric_states << " states, " << parametric_transitions
          << " transitions" << (parametric_quotient ? ", " + std::to_string(parametric_quotient) + " modulo branching bisimilarity" : std::string())
          << ": "
          << (parametric_verified                                    ? "verified"
              : !parametric_complete                                 ? "not complete"
              : parametric_errors.empty() && !parametric_unknown.empty() ? "not proven"
                                                                     : "FAILS")
          << "\n";
    for (const auto& n : parametric_notes) o << "    note: " << n << "\n";
    for (const auto& n : parametric_unknown) o << "    not proven: " << n << "\n";
    if (!parametric.empty()) {
        std::size_t n = 0, e = 0;
        for (const auto& l : parametric) {
            n += l.nodes;
            e += l.edges.size();
        }
        o << "  parametric (registers, transactions): " << parametric.size() << " automata, " << n << " states, " << e
          << " transitions in all (ParametricLts)\n";
        if (compact_states)
            o << "  the runs drawn (their chains of plain steps merged): " << compact_states << " states, " << compact_transitions
              << " transitions\n";
    }
    if (concurrency.polyadic) {
        o << "  concurrency: polyadic, " << concurrency.steps << " steps of two constituents\n";
        for (const auto& t : concurrency.together) o << "    together: " << t << "\n";
        for (const auto& r : concurrency.races) o << "    race on " << r << "\n";
    }
    for (const auto& w : pathways)
        o << "  pathway " << w.text << "  ≡  " << w.formula << ": " << (w.holds ? "holds" : "FAILS") << (w.holds || w.detail.empty() ? "" : " -- " + w.detail) << "\n";
    for (const auto& p : properties)
        o << "  property " << p.name << " (" << p.text << "): " << (p.holds ? "holds" : "FAILS") << (p.detail.empty() || p.holds ? "" : " -- " + p.detail) << "\n";
    for (const auto& i : intents)
        if (!i.outputs.empty()) {
            o << "  " << i.intent << " (" << i.entry << ") answers:";
            for (const auto& v : i.outputs) o << " " << v;
            o << "\n";
        }
    for (const auto& e : errors) o << "  error: " << e << "\n";
    if (!certified) {
        o << "\nno certification: the program is not correct.\n";
        return o.str();
    }
    o << "\n== certified cost (steps of the compiled system; CerCo's labelling approach)\n";
    for (const auto& f : functions) {
        o << "  " << f.function << ": " << f.formula << "   " << f.big_o << ", at most " << fmt(f.worst) << "\n";
        for (const auto& n : f.notes) o << "      note: " << n << "\n";
    }
    o << "\n== certified messages (between locations: a remote call's request and reply; the same labels)\n";
    for (const auto& f : functions)
        o << "  " << f.function << ": " << f.messages << "   " << f.messages_big_o << ", at most " << fmt(f.messages_worst) << "\n";
    o << "\n== the users' computations\n";
    for (const auto& i : intents) {
        o << "  " << i.intent << " -> " << i.entry << "\n";
        o << "      cost: " << i.formula << "   " << i.big_o << "\n";
        o << "      worst case over the contract: " << fmt(i.worst) << " steps\n";
        o << "      bound on this data: " << fmt(i.bound) << " steps; measured: " << i.measured_min << ".." << i.measured_max << "\n";
        o << "      messages: " << i.messages << "   " << i.messages_big_o << "; worst case " << fmt(i.messages_worst)
          << "; on this data " << fmt(i.messages_bound) << "; measured: " << i.messages_measured_min << ".." << i.messages_measured_max << "\n";
        o << "      distributed time: " << i.messages << " message delays (sequential: a call waits for its reply); with a latency δ, at most "
          << fmt(i.bound) << " steps + " << fmt(i.messages_bound) << "δ on this data\n";
        if (!tariff.empty())
            o << "      fee: " << fmt(i.fee) << " (" << tariff << " per step; at most " << fmt(i.fee_worst) << " for any data in the contract)\n";
    }
    if (intents.size() > 1) {
        double m = 0, longest = 0;
        for (const auto& i : intents) {
            m += i.messages_bound;
            longest = std::max(longest, i.messages_bound);
        }
        o << "  all the users together: at most " << fmt(m) << " messages; distributed time at least " << fmt(longest)
          << " and at most " << fmt(m) << " message delays (the computations overlap, or wait for each other's locks)\n";
    }
    return o.str();
}

// ---------------------------------------------------------------- the driver

namespace {
Report run_checked(const Specification& spec, const RunOptions& opt);
}

Report run(const Specification& spec, const RunOptions& opt) {
    if (chr::uses_christine(spec)) {
        // the Christine calls compiled into the services (private code), then the rest as usual
        Specification lowered = spec;
        std::vector<PrivateFunction> fns;
        try {
            fns = chr::lower(lowered);
        } catch (const std::exception& e) {
            Report r;
            r.architecture = spec.name;
            r.errors.push_back(e.what());
            return r;
        }
        Report r = run(lowered, opt);
        r.christine = std::move(fns);
        for (const auto& o : lowered.ontologies)
            if (std::none_of(spec.ontologies.begin(), spec.ontologies.end(), [&](const OntologyDecl& x) { return x.name == o.name; }))
                r.christine_ontologies.push_back(o);
        return r;
    }
    if (place::needs_placement(spec)) {
        // the activities of the rules placed in the services: the placements in order, the first certified
        auto pl = std::make_shared<place::Placement>(place::rank(spec));
        Report first;
        bool have_first = false;
        if (pl->failures.empty()) {
            for (const auto& a : pl->ranked) {
                const Specification placed = place::apply(spec, pl->activities, a);
                Report rep = run(placed, opt);
                place::Attempt at;
                at.assignment = a;
                at.certified = rep.certified;
                at.errors = rep.errors;
                for (const auto& p : rep.properties)
                    if (!p.holds) at.errors.push_back("property " + p.name + " fails");
                for (const auto& p : rep.pathways)
                    if (!p.holds) at.errors.push_back("pathway " + p.text + " fails");
                pl->attempts.push_back(at);
                if (rep.certified) {
                    pl->chosen = pl->attempts.size() - 1;
                    pl->spec = placed;
                    rep.placement = pl;
                    return rep;
                }
                if (!have_first) {
                    first = std::move(rep);
                    have_first = true;
                }
            }
            pl->failures.push_back(place::Failure{place::Failure::Kind::none_certified, std::nullopt});
        }
        if (!have_first) first.architecture = spec.name;
        for (const auto& f : pl->failures) first.errors.push_back("placement: " + f.to_string(pl->activities));
        first.certified = false;
        first.placement = pl;
        // (the input, for printing the candidates)
        if (pl->spec.services.empty()) pl->spec = spec;
        return first;
    }
    if (!gen::needs_synthesis(spec)) {
        // the conditions on calls and returns, read in their function's scope (old, new, results)
        Specification scoped = spec;
        gen::scope_conditions(scoped);
        return run_checked(scoped, opt);
    }
    // the functions without a body: generated (While, as abstract syntax), then deployed and verified
    auto syn = std::make_shared<gen::Synthesis>(gen::synthesise(spec));
    if (!syn->ok()) {
        Report rep;
        rep.architecture = spec.name;
        rep.synthesis = syn;
        for (const auto& f : syn->failures) rep.errors.push_back("generation: " + f.to_string(syn->spec));
        return rep;
    }
    Report rep = run_checked(syn->spec, opt);
    rep.synthesis = syn;
    return rep;
}


namespace {

/// The leaves of a term (prefixes, choices), with the path of the ambients they are in.
void leaves(const amb::P& p, const std::string& path, std::vector<std::pair<std::string, amb::P>>& out) {
    using K = amb::Proc::Kind;
    if (p->kind() == K::par) {
        for (const auto& k : p->kids()) leaves(k, path, out);
    } else if (p->kind() == K::amb) {
        leaves(p->body(), path.empty() ? p->name() : path + "/" + p->name(), out);
    } else if (p->kind() != K::nil) {
        out.emplace_back(path, p);
    }
}

/// Who performs a step: from its label, else from what changed in the configuration.
std::pair<std::string, std::string> owner_of(const std::string& label, const amb::Term& from, const amb::Term& to) {
    auto after = [&](const std::string& tag) -> std::optional<std::string> {
        const auto at = label.find(tag);
        if (at == std::string::npos) return std::nullopt;
        auto e = at + tag.size();
        while (e < label.size() && (std::isalnum(static_cast<unsigned char>(label[e])) || label[e] == '_' || label[e] == '.')) ++e;
        return label.substr(at + tag.size(), e - at - tag.size());
    };
    if (label.find(constituent_separator()) != std::string::npos) {
        const auto head = label.substr(0, label.find(constituent_separator()));
        auto o = owner_of(head, from, to);
        return {"polyadic", o.second};
    }
    if (auto f = after("τ⟨call:")) return {"call", *f};
    if (auto f = after("τ⟨ret:")) return {"ret", *f};
    if (label.rfind("client_", 0) == 0) return {"user", label.substr(7, label.find(':') - 7)};
    // a messenger moving (rq#k, rt#k): the link it carries
    for (const char* m : {"rq#", "rt#"}) {
        const auto at = label.find(m);
        if (at == std::string::npos || label.find("τ") != std::string::npos) continue;
        auto e = at + 3;
        while (e < label.size() && std::isdigit(static_cast<unsigned char>(label[e]))) ++e;
        const std::string id = label.substr(at + 3, e - at - 3);
        const std::string& k = from.key;
        const auto r = k.find("rq#" + id + "[");
        if (r != std::string::npos) {
            const auto l = k.find("@link:", r);
            const auto close = l == std::string::npos ? std::string::npos : k.find("⌋", l);
            if (close != std::string::npos) return {"link", k.substr(l + 6, close - l - 6)};
        }
        return {"link", std::string(m) + id};
    }
    // what changed: the leaves of `from` that are not in `to`
    std::vector<std::pair<std::string, amb::P>> a, b;
    for (const auto& x : from.level) leaves(x, "", a);
    for (const auto& x : to.level) leaves(x, "", b);
    std::multiset<std::string> in_a, in_b;
    for (const auto& [path, p] : a) in_a.insert(path + "|" + p->key());
    for (const auto& [path, p] : b) in_b.insert(path + "|" + p->key());
    std::vector<const amb::P*> changed;  // removed, then added
    {
        auto keep = in_b;
        for (const auto& [path, p] : a)
            if (auto it = keep.find(path + "|" + p->key()); it != keep.end()) keep.erase(it);
            else changed.push_back(&p);
        auto keep2 = in_a;
        for (const auto& [path, p] : b)
            if (auto it = keep2.find(path + "|" + p->key()); it != keep2.end()) keep2.erase(it);
            else changed.push_back(&p);
    }
    for (const amb::P* pp : changed) {
        const amb::P& p = *pp;
        const std::string& k = p->key();
        // the function whose body this is: its first answer ret:S.f!
        for (auto at = k.find("ret:"); at != std::string::npos; at = k.find("ret:", at + 1)) {
            auto e = at + 4;
            while (e < k.size() && (std::isalnum(static_cast<unsigned char>(k[e])) || k[e] == '_' || k[e] == '.')) ++e;
            if (e < k.size() && k[e] == '!') return {"step", k.substr(at + 4, e - at - 4)};
        }
        // the continuation of a function's body: a constant S.f/…
        for (auto at = k.find('/'); at != std::string::npos; at = k.find('/', at + 1)) {
            auto b = at;
            while (b > 0 && (std::isalnum(static_cast<unsigned char>(k[b - 1])) || k[b - 1] == '_' || k[b - 1] == '.')) --b;
            std::string f = k.substr(b, at - b);
            // (after a prefix's dot: x4:=x1.S.f/…) the last two parts
            const auto last = f.rfind('.');
            if (last == std::string::npos || last == 0 || last + 1 == f.size()) continue;
            const auto before = f.rfind('.', last - 1);
            if (before != std::string::npos) f = f.substr(before + 1);
            return {"step", f};
        }
        const auto done = k.find(".done");
        if (done != std::string::npos) {
            const auto at = k.rfind('@', done);
            if (at != std::string::npos) return {"user", k.substr(at + 1, done - at - 1)};
        }
        if (k.rfind("call:", 0) == 0) return {"step", k.substr(5, k.find('?') - 5)};
    }
    return {"step", ""};
}

template <class G>
std::shared_ptr<const LtsExport> export_lts_impl(const G& g, const Graph& gr, const amb::RegisterTable& regs,
                                                 const Specification& spec) {
    auto out = std::make_shared<LtsExport>();
    out->initial = gr.initial;
    for (std::size_t r = 0; r < regs.size(); ++r) out->registers.push_back(regs[r].name);
    for (std::size_t q = 0; q < g.states.size(); ++q) {
        std::vector<std::string> v(regs.size());
        for (const auto& [r, n] : g.states[q]->store)
            if (r < v.size()) v[r] = n.to_string();
        out->stores.push_back(std::move(v));
        out->aborted.push_back(gr.aborted[q]);
        out->final.push_back(gr.succ[q].empty());
    }
    std::vector<std::vector<std::size_t>> index(gr.succ.size());  // per state, its edges
    for (std::size_t q = 0; q < gr.succ.size(); ++q)
        for (const auto& [l, d] : gr.succ[q]) {
            LtsExport::Edge e;
            e.src = q;
            e.dst = d;
            e.label = l;
            const auto colon = l.find(": ");
            if (colon != std::string::npos && l.find(' ') > colon) e.location = l.substr(0, colon);
            auto [kind, who] = owner_of(l, g.states[q]->term, g.states[d]->term);
            e.kind = kind;
            e.owner = who;
            auto [w, rd] = effects(l);
            e.writes.assign(w.begin(), w.end());
            e.reads.assign(rd.begin(), rd.end());
            e.weight = static_cast<std::size_t>(step_weight(l));
            index[q].push_back(out->edges.size());
            out->edges.push_back(std::move(e));
        }
    // the messengers whose link was not found: the link of the request with the same number
    {
        std::map<std::string, std::string> by_id;
        for (const auto& e : out->edges)
            if (e.kind == "link" && e.owner.find("->") != std::string::npos)
                for (const char* m : {"rq#", "rt#"})
                    if (auto at = e.label.find(m); at != std::string::npos) {
                        auto x = at + 3;
                        while (x < e.label.size() && std::isdigit(static_cast<unsigned char>(e.label[x]))) ++x;
                        by_id.emplace(e.label.substr(at + 3, x - at - 3), e.owner);
                    }
        for (auto& e : out->edges)
            if (e.kind == "link" && (e.owner.rfind("rq#", 0) == 0 || e.owner.rfind("rt#", 0) == 0))
                if (auto it = by_id.find(e.owner.substr(3)); it != by_id.end()) e.owner = it->second;
    }
    // the steps still without an owner: the service of the registers they use (S.x), its only
    // function, or the function a register is named after (S.f_x, S.f.x)
    for (auto& e : out->edges) {
        if (!e.owner.empty()) continue;
        std::vector<std::string> rs = e.writes;
        rs.insert(rs.end(), e.reads.begin(), e.reads.end());
        for (const auto& r : rs) {
            const auto dot = r.find('.');
            if (dot == std::string::npos || !e.owner.empty()) continue;
            const std::string sv = r.substr(0, dot), rest = r.substr(dot + 1);
            for (const auto& x : spec.services) {
                if (x.name != sv) continue;
                for (const auto& f : x.functions)
                    if (rest.rfind(f.name + "_", 0) == 0 || rest.rfind(f.name + ".", 0) == 0) e.owner = sv + "." + f.name;
                if (e.owner.empty() && x.functions.size() == 1) e.owner = sv + "." + x.functions[0].name;
            }
        }
    }
    // the actions a formula is about
    std::function<void(const Hml&, std::vector<ActionSpec>&)> actions = [&](const Hml& h, std::vector<ActionSpec>& as) {
        for (const auto& a : h.actions) as.push_back(a);
        for (const auto& a : h.args) as.push_back(a.action);
        for (const auto& k : h.kids) actions(k, as);
    };
    auto about = [&](const Hml& f, const std::vector<bool>& s, std::vector<std::size_t>& states, std::vector<std::size_t>& edges) {
        for (std::size_t q = 0; q < s.size(); ++q)
            if (s[q]) states.push_back(q);
        std::vector<ActionSpec> as;
        actions(f, as);
        for (std::size_t q = 0; q < s.size(); ++q)
            if (s[q])
                for (const auto e : index[q])
                    if (std::any_of(as.begin(), as.end(), [&](const ActionSpec& a) { return a.matches(out->edges[e].label); })) edges.push_back(e);
    };
    for (const auto& p : spec.properties) {
        if (p.deadlockfree) continue;
        try {
            about(p.formula, sat(gr, p.formula), out->property_states[p.name], out->property_edges[p.name]);
        } catch (const std::exception&) {
        }
    }
    for (const auto& w : spec.pathways) {
        const Hml f = w.formula();
        std::vector<std::size_t> st, ed;
        try {
            about(f, sat(gr, f), st, ed);
        } catch (const std::exception&) {
        }
        if (w.kind == Pathway::Kind::require || w.kind == Pathway::Kind::leadsto) {
            // a shortest run to a step of the connection
            std::vector<ActionSpec> as;
            actions(f, as);
            std::vector<long> via(gr.succ.size(), -1);
            std::vector<char> seen(gr.succ.size(), 0);
            std::deque<std::size_t> q;
            q.push_back(gr.initial);
            seen[gr.initial] = 1;
            std::optional<std::size_t> hit;
            while (!q.empty() && !hit) {
                const auto x = q.front();
                q.pop_front();
                for (const auto e : index[x]) {
                    if (std::any_of(as.begin(), as.end(), [&](const ActionSpec& a) { return a.kind == ActionSpec::Kind::link && a.matches(out->edges[e].label); })) {
                        hit = e;
                        break;
                    }
                    const auto d = out->edges[e].dst;
                    if (!seen[d]) {
                        seen[d] = 1;
                        via[d] = static_cast<long>(e);
                        q.push_back(d);
                    }
                }
            }
            ed.clear();
            if (hit) {
                ed.push_back(*hit);
                for (std::size_t x = out->edges[*hit].src; via[x] >= 0; x = out->edges[static_cast<std::size_t>(via[x])].src) ed.push_back(static_cast<std::size_t>(via[x]));
                std::reverse(ed.begin(), ed.end());
            }
        }
        out->pathway_states[w.to_string()] = std::move(st);
        out->pathway_edges[w.to_string()] = std::move(ed);
    }
    return out;
}

}  // namespace

namespace {
template <class G>
std::shared_ptr<const LtsExport> export_lts(const G& g, const Graph& gr, const amb::RegisterTable& regs, const Specification& spec) {
    return export_lts_impl(g, gr, regs, spec);
}

/// Dead code elimination, relative to the clients' API (amb::arch::dead_code): the functions no
/// client reaches, the services left with none (and called by nobody), the branches no instance takes
/// (a test the abstract interpretation decides: the other branch replaces it), the loops never
/// entered, the location variables no reached code uses (unless a formula reads them) -- removed
/// from the deployed specification, and so from all that is generated from it
Specification eliminate_dead(Specification s, const amb::arch::DeadCode& dc, const amb::RegisterTable& regs,
                             std::vector<std::string>& notes) {
    std::string formulas;
    for (const auto& p : s.properties) formulas += " " + p.to_string();
    for (const auto& w : s.pathways) formulas += " " + w.to_string();
    std::function<std::vector<Statement>(const std::vector<Statement>&, const std::string&)> prune =
        [&](const std::vector<Statement>& ss, const std::string& fn) {
            std::vector<Statement> out;
            for (const Statement& st : ss) {
                const auto at = std::make_pair(fn, st.line);
                if (st.kind == Statement::Kind::ite && st.line > 0) {
                    const bool no_then = dc.dead_then.contains(at), no_else = dc.dead_else.contains(at);
                    if (no_then != no_else) {
                        notes.push_back(fn + ", line " + std::to_string(st.line) + ": the test is " + (no_then ? "false" : "true") +
                                        " for every instance -- its " + (no_then ? "then" : "else") + "-branch removed");
                        for (auto& k : prune(no_then ? st.otherwise : st.body, fn)) out.push_back(std::move(k));
                        continue;
                    }
                }
                if (st.kind == Statement::Kind::loop && st.line > 0 && dc.dead_loop.contains(at)) {
                    notes.push_back(fn + ", line " + std::to_string(st.line) + ": the loop never runs -- removed");
                    continue;
                }
                Statement k = st;
                k.body = prune(st.body, fn);
                k.otherwise = prune(st.otherwise, fn);
                out.push_back(std::move(k));
            }
            return out;
        };
    std::vector<Service> kept;
    for (auto& sv : s.services) {
        std::vector<FunctionDecl> fs;
        for (auto& f : sv.functions) {
            const std::string fn = sv.name + "." + f.name;
            if (dc.dead(fn)) {
                notes.push_back(fn + ": no client reaches it -- removed");
                continue;
            }
            f.body = prune(f.body, fn);
            fs.push_back(std::move(f));
        }
        if (fs.empty() && !sv.functions.empty()) {
            notes.push_back("service " + sv.name + ": none of its functions is reached -- removed");
            continue;
        }
        sv.functions = std::move(fs);
        kept.push_back(std::move(sv));
    }
    s.services = std::move(kept);
    for (auto& l : s.locations) {
        std::vector<Variable> vs;
        for (auto& v : l.variables) {
            const std::string name = l.name + "." + v.name;
            const auto x = regs.find(name);
            if (x && !dc.used.contains(*x) && formulas.find(v.name) == std::string::npos) {
                notes.push_back("variable " + name + ": no reached code uses it -- removed");
                continue;
            }
            vs.push_back(std::move(v));
        }
        l.variables = std::move(vs);
    }
    return s;
}

/// The probes, by the alignment that resolved them: x := probe "p"(a = e, …) becomes x := call T.g(…),
/// its arguments in T.g's order (each parameter given the probe argument the mapping assigns it)
Specification resolve_probes(Specification s, const std::vector<ProbeDiscovery>& found) {
    // (the callees' parameters first: the services are rewritten below)
    std::map<std::string, std::vector<std::string>> params;
    for (const auto& x : s.services)
        for (const auto& f : x.functions) {
            auto& ps = params[x.name + "." + f.name];
            for (const auto& p : f.params) ps.push_back(p.name);
        }
    std::function<void(std::vector<Statement>&, const std::string&)> walk = [&](std::vector<Statement>& ss, const std::string& where) {
        for (auto& st : ss) {
            walk(st.body, where);
            walk(st.otherwise, where);
            if (st.kind != Statement::Kind::invoke || !st.invocation || !st.invocation->probe) continue;
            Invocation& v = *st.invocation;
            const ProbeDiscovery* d = nullptr;
            for (const auto& x : found)
                if (x.where == where && x.probe == v.function && !x.chosen.empty()) d = &x;
            if (!d) continue;  // (not resolved: the deployment failed, and says why)
            const auto dot = d->chosen.find('.');
            const auto& ps = params[d->chosen];
            std::vector<Expr> args(ps.size());
            bool complete = true;
            for (std::size_t i = 0; i < ps.size(); ++i) {
                bool given = false;
                for (const auto& [arg, param] : d->mapping)
                    if (param == ps[i])
                        for (const auto& [n, e] : v.named)
                            if (n == arg) {
                                args[i] = e;
                                given = true;
                            }
                complete = complete && given;
            }
            if (!complete) continue;
            v.probe = false;
            v.service = d->chosen.substr(0, dot);
            v.function = d->chosen.substr(dot + 1);
            v.args = std::move(args);
            v.named.clear();
        }
    };
    for (auto& x : s.services)
        for (auto& f : x.functions) walk(f.body, x.name + "." + f.name);
    return s;
}

Report run_checked(const Specification& spec, const RunOptions& opt) {
    Report rep;
    rep.architecture = spec.name;
    rep.deployed = std::make_shared<const Specification>(spec);
    if (spec.tariff) rep.tariff = fmt(spec.tariff->to_double());

    // the embedding
    std::unique_ptr<onto::Embedding> emb;
    const std::string nb = !opt.numberbatch_override.empty() ? opt.numberbatch_override : spec.numberbatch ? spec.numberbatch_file : "";
    if (!nb.empty())
        emb = std::make_unique<onto::Numberbatch>(nb, "en", 0.8, spec.average ? onto::Numberbatch::Phrases::average
                                                                             : onto::Numberbatch::Phrases::lookup);
    else
        emb = std::make_unique<onto::DiceDistance>();

    // the equations: one system, names unique
    {
        std::set<std::string> names;
        for (const auto& e : spec.equations)
            if (!names.insert(e.name).second) rep.errors.push_back("the variable " + e.name + " is defined by two equations");
        for (const auto& p : spec.properties)
            if (names.contains(p.name)) rep.errors.push_back("the property " + p.name + " has the name of a variable");
        if (!rep.errors.empty()) return rep;
    }

    // the TBox: the structure of the data
    rep.tbox = tbox::reason(spec);

    // the graphs of the formulas, and their traces
    for (const auto& gen : spec.generates) {
        GeneratedModel gm;
        gm.source = gen.source;
        try {
            declare::Env env;
            env.polyadic = spec.polyadic;
            Hml f;
            bool found = false;
            for (const auto& p : spec.properties)
                if (p.name == gen.source && !p.deadlockfree) {
                    f = p.formula;
                    found = true;
                }
            for (const auto& e : spec.equations)
                if (e.name == gen.source) {
                    f = Hml{Hml::Kind::var, false, {}, {}, {}};
                    f.name = e.name;
                    found = true;
                }
            if (!found) throw std::invalid_argument("no property or equation named " + gen.source);
            for (const auto& e : spec.equations) env.defs[e.name] = declare::Env::Def{e.least, Hml{}};
            for (const auto& e : spec.equations) env.defs[e.name].body = declare::expand(e.body, env);
            gm.formula = f.to_string();
            const Hml x = declare::expand(f, env);
            const auto al = declare::alphabet(x, env);
            const auto graph = declare::build(x, env, al, declare::representative_letters(al, spec.polyadic));
            gm.states = graph.states.size();
            gm.edges = graph.edge_count();
            gm.pruned = graph.pruned;
            gm.letters = graph.letters.size();
            for (char a : graph.accepting) gm.accepting += a;
            // the same trace may differ only in data no condition of its steps describes: shown once
            std::set<std::string> shown;
            for (const auto& t : declare::traces(graph, 4 * gen.traces, gen.min_length, gen.max_length)) {
                std::string line;
                const auto values = declare::witness(graph, t);  // consistent along the trace
                for (std::size_t i = 0; i < t.size(); ++i)
                    line += (line.empty() ? "" : " · ") + graph.letters[t[i]].to_string(values[i]);
                if (line.empty()) line = "(the empty trace)";
                if (shown.insert(line).second && gm.traces.size() < gen.traces) gm.traces.push_back(line);
            }
        } catch (const std::exception& e) {
            gm.error = e.what();
        }
        rep.generated.push_back(std::move(gm));
    }

    for (const auto& w : spec.pathways)
        if (w.kind == Pathway::Kind::forbid || w.kind == Pathway::Kind::disable) rep.pruned.push_back(w.to_string());

    std::vector<std::string> all;
    for (const auto& i : spec.intents) all.push_back(i.name);
    A::CompileOptions copt{spec.automatic_sync ? A::SyncPolicy::automatic : A::SyncPolicy::none};
    if (opt.obligation_seconds > 0)
        // (each obligation decided once: the measured runs compile the architecture again)
        copt.decider = [&opt, cache = std::make_shared<std::map<std::string, A::ObligationAnswer>>()](const A::ObligationQuery& q) {
            const std::string key = q.report->function + "|" + std::to_string(q.open->label) + "|" +
                                    (q.open->var ? std::to_string(*q.open->var) : mdf::to_source(*q.open->operand)) + "|" + q.open->required.to_string();
            if (auto it = cache->find(key); it != cache->end()) return it->second;
            // the function's program as 64-bit words, the obligation as a reachability question
            bitprecise::ProgramQuestion pq;
            pq.program = q.report->program.get();
            pq.words = q.report->words;
            for (const auto& [x, in] : q.report->contract.inputs)
                if (!q.report->havoc.contains(x)) pq.inputs[x] = in.range;
            for (nat x : q.report->havoc) {
                auto it = q.report->contract.inputs.find(x);
                pq.havoc[x] = it != q.report->contract.inputs.end() ? it->second.range : Interval::top();
            }
            pq.label = q.open->label;
            pq.var = q.open->var;
            pq.operand = q.open->operand;
            pq.required = q.open->required;
            pq.name = q.name;
            bitprecise::Options bo;
            bo.timeout = opt.obligation_seconds;
            const auto r = bitprecise::decide_program(pq, bo);
            A::ObligationAnswer a;
            if (r.answer == bitprecise::Result::Answer::unsatisfiable && r.certified) {
                a.proven = true;
                a.note = "proven bit-precisely by " + r.engine + " (" + r.certificate + ")";
            } else if (r.answer == bitprecise::Result::Answer::satisfiable && r.certified) {
                a.note = "violated: " + r.certificate;
            } else {
                a.note = "not decided bit-precisely: " + r.reason;
            }
            (*cache)[key] = a;
            return a;
        };

    // deployment: build, resolve the probes (statically), lower
    S::ServiceArchitecture s(*emb);
    if (spec.threshold) s.max_cost(*spec.threshold);
    A::Architecture arch;
    try {
        Builder b{spec, &s, {}, {}};
        b.build(all);
        arch = s.lower();
        rep.composed = true;
        for (nat x = 0; x < arch.registers().size(); ++x) {
            const mdf::Machine m = arch.registers()[x].machine;
            rep.machine_kinds[arch.registers()[x].name] = m == mdf::Machine::int64 ? 1 : m == mdf::Machine::binary64 ? 2 : 0;
        }
    } catch (const std::exception& e) {
        rep.errors.push_back(std::string("composition refused: ") + e.what());
    }
    {  // the requirements together, before any run: short-circuits and contradictions, in polynomial time
        std::vector<Hml> reqs;
        for (const auto& p : spec.properties)
            if (!p.deadlockfree) reqs.push_back(p.formula);
        if (!reqs.empty()) {
            const auto t0 = std::chrono::steady_clock::now();
            const auto r = reducer::reduce(reqs, reducer::options_of(spec));
            if (std::getenv("ORCH_TIMING"))
                std::cerr << "reducer: " << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << " s, "
                          << r.theory_questions << " questions\n";
            rep.requirements_unsatisfiable = r.verdict == reducer::Verdict::unsatisfiable;
            rep.requirements_together = r.to_string();
        }
    }
    for (const auto& d : s.discoveries()) {
        rep.discoveries.push_back(d.to_string());
        rep.probe_discoveries.push_back(ProbeDiscovery{d.where, d.probe, d.chosen, d.exact, d.cost, d.mapping, d.candidates});
    }
    // after the semantic resolution, a probe is the call it was resolved to: the deployed
    // specification (and everything generated from it) has classical calls only
    rep.deployed = std::make_shared<const Specification>(resolve_probes(spec, rep.probe_discoveries));
    if (!rep.composed) return rep;
    // dead code, relative to the clients' API: eliminated from the deployed specification, which is
    // then what is compiled, run, verified and generated
    if (opt.eliminate_dead && !spec.intents.empty()) {
        try {
            const A::DeadCode dc = A::dead_code(arch);
            Specification live = eliminate_dead(*rep.deployed, dc, arch.registers(), rep.dead_code);
            if (!rep.dead_code.empty()) {
                S::ServiceArchitecture s2(*emb);
                if (live.threshold) s2.max_cost(*live.threshold);
                Builder b2{live, &s2, {}, {}};
                b2.build(all);
                arch = s2.lower();
                rep.deployed = std::make_shared<const Specification>(std::move(live));
            }
        } catch (const std::exception& e) {
            rep.dead_code.push_back(std::string("(not eliminated: ") + e.what() + ")");
        }
    }
    for (const auto& ca : s.call_alignments()) {
        std::string calls;
        for (const auto& c : ca.calls) calls += (calls.empty() ? "" : ", ") + c;
        rep.alignments.push_back(ca.caller + " -> " + ca.callee + ": " + calls);
        ServiceLink sl{ca.caller, ca.callee, ca.calls, {}};
        if (ca.alignment)
            for (const auto& t : ca.alignment->concepts()) {
                ConceptAlignment x{AlignedPair{t.src.to_string(), t.dst.to_string(), t.score}, {}};
                for (const auto& f : ca.alignment->fields(t)) x.fields.push_back(AlignedPair{f.src.to_string(), f.dst.to_string(), f.score});
                sl.alignment.push_back(std::move(x));
            }
        rep.links.push_back(std::move(sl));
    }

    // compilation: contracts, deadlocks
    A::Compiled c;
    try {
        c = arch.compile(copt);
        rep.deadlock_free = c.deadlock.deadlocks.empty();
    } catch (const std::exception& e) {
        rep.errors.push_back(std::string("deployment refused: ") + e.what());
        return rep;
    }
    rep.verified = true;
    for (const auto& r : c.reports) {
        if (!r.verified) rep.verified = false;
        for (const auto& it : r.obligations)
            if (!it.proven) rep.unproven.push_back(r.function + ": " + it.what);
            else if (it.what.find(" -- proven bit-precisely") != std::string::npos) rep.bitprecise.push_back(r.function + ": " + it.what);
    }

    // the compiled system, in LaTeX (the IDE)
    if (opt.export_lts) rep.latex = latex_view(c);
    // the runs of all the intents together, with the confluence of private steps: a component's own
    // assignments to its own registers commute with everything else (amb::Options::private_registers)
    const amb::Inputs in = inputs_of(spec, all);
    amb::Options red = opt.reduce ? reduction_of(spec, c.regs) : amb::Options{};
    // the cycle proviso for the local choices: every function terminates (its cost is bounded)
    red.reduce_local_choices = std::all_of(c.costs.begin(), c.costs.end(), [](const auto& fc) { return amb::cost::finite(fc.second.formula); });
    auto g = amb::concrete_lts(c.system, c.defs, c.regs, in, opt.max_states, {}, red);
    if (!g.complete) rep.errors.push_back("the LTS of the intents exceeds " + std::to_string(opt.max_states) + " states: not checked");
    Graph gr = graph_of(g);
    gr.equations = &spec.equations;
    // races, on these runs: a reachable state where two processes have conflicting accesses to a
    // location variable both enabled (the steps re-expanded without reduction: every enabled one)
    {
        std::vector<bool> shared(c.regs.size(), false);
        for (std::size_t x = 0; x < c.regs.size(); ++x) {
            const amb::Register& r = c.regs[x];
            if (!r.private_to.empty() || r.travels) continue;
            for (const auto& l : spec.locations) shared[x] = shared[x] || r.owner == l.name;
        }
        // the schedules: the first step reaching each state
        std::vector<long> parent(g.states.size(), -1);
        std::vector<std::string> by(g.states.size());
        std::vector<bool> seen(g.states.size(), false);
        std::vector<std::size_t> todo{g.initial};
        seen[g.initial] = true;
        std::vector<std::vector<std::pair<std::string, std::size_t>>> succ(g.states.size());
        for (const auto& r : g.lts.R) succ[r.src].emplace_back(r.label, r.dst);
        for (std::size_t k = 0; k < todo.size(); ++k)
            for (const auto& [l, d] : succ[todo[k]])
                if (!seen[d]) {
                    seen[d] = true;
                    parent[d] = static_cast<long>(todo[k]);
                    by[d] = l;
                    todo.push_back(d);
                }
        std::set<std::string> found;
        const auto names = c.regs.naming();
        for (std::size_t q : todo) {
            if (rep.races.size() >= 5) break;
            struct Access {
                std::string who, label;
                std::set<amb::nat> w, r;
            };
            std::vector<Access> acc;
            for (const auto& [ds, d] : amb::concrete_steps(*g.states[q], c.defs, c.regs, in)) {
                if (ds.step.who.empty()) continue;
                Access a{ds.step.who, ds.action, {}, {}};
                for (const auto& e : ds.step.effects) {
                    if ((e.kind == amb::Effect::Kind::assign || e.kind == amb::Effect::Kind::input) && shared[e.reg]) a.w.insert(e.reg);
                    if (e.value)
                        for (amb::nat x : amb::reads(*e.value))
                            if (shared[x]) a.r.insert(x);
                    if (e.cond)
                        for (amb::nat x : amb::reads(*e.cond))
                            if (shared[x]) a.r.insert(x);
                }
                if (!a.w.empty() || !a.r.empty()) acc.push_back(std::move(a));
            }
            for (std::size_t i = 0; i < acc.size(); ++i)
                for (std::size_t j = i + 1; j < acc.size(); ++j) {
                    if (acc[i].who == acc[j].who) continue;
                    std::optional<amb::nat> clash;
                    for (amb::nat x : acc[i].w)
                        if (acc[j].w.count(x) || acc[j].r.count(x)) clash = x;
                    for (amb::nat x : acc[j].w)
                        if (acc[i].r.count(x)) clash = x;
                    if (!clash) continue;
                    const std::string var = c.regs[*clash].name;
                    if (!found.insert(var).second) continue;
                    std::vector<std::string> path;
                    for (long v = static_cast<long>(q); parent[static_cast<std::size_t>(v)] >= 0; v = parent[static_cast<std::size_t>(v)]) path.push_back(by[static_cast<std::size_t>(v)]);
                    std::reverse(path.begin(), path.end());
                    std::string sched;
                    for (std::size_t k = 0; k < path.size(); ++k) sched += "\n      " + std::to_string(k + 1) + ". " + path[k];
                    rep.races.push_back("race on " + var + ": after the schedule" + (sched.empty() ? std::string(" (the start)") : sched) +
                                        "\n    both are enabled, in either order:\n      " + acc[i].label + "\n      " + acc[j].label);
                }
        }
        // the sufficient conditions, on the deployed code: two processes (components of one location),
        // the same location variable, not both in a critical section (atomic, or the automatic locks),
        // one of the two a write -- a race even if these runs do not reach it (other data could)
        struct Use {
            std::string fn;
            bool write, guarded;
        };
        std::map<std::string, std::map<std::string, std::vector<Use>>> uses;  // location var -> component -> uses
        for (const auto& sv : spec.services) {
            const Location* loc = nullptr;
            for (const auto& l : spec.locations)
                if (l.name == sv.location) loc = &l;
            if (!loc) continue;
            for (const auto& f : sv.functions) {
                auto is_var = [&](const std::string& n) {
                    for (const auto& p : f.params)
                        if (p.name == n) return false;
                    for (const auto& [x, t] : sv.locals)
                        if (x == n) return false;
                    for (const auto& v : loc->variables)
                        if (v.name == n) return true;
                    return false;
                };
                std::function<void(const Expr&, bool)> ex = [&](const Expr& e, bool atomic) {
                    if (e.kind == Expr::Kind::target && is_var(e.target.name))
                        uses[loc->name + "." + e.target.name][sv.name].push_back({sv.name + "." + f.name, false, atomic || spec.automatic_sync});
                    for (const auto& k : e.kids) ex(k, atomic);
                };
                std::function<void(const Cond&, bool)> cx = [&](const Cond& c, bool atomic) {
                    for (const auto& e : c.sides) ex(e, atomic);
                    for (const auto& k : c.kids) cx(k, atomic);
                };
                std::function<void(const std::vector<Statement>&, bool)> sx = [&](const std::vector<Statement>& ss, bool atomic) {
                    for (const auto& st : ss) {
                        const bool in = atomic || st.kind == Statement::Kind::atomic;
                        if (st.target && is_var(st.target->name))
                            uses[loc->name + "." + st.target->name][sv.name].push_back({sv.name + "." + f.name, true, in || spec.automatic_sync});
                        ex(st.value, in);
                        cx(st.cond, in);
                        if (st.invocation) {
                            for (const auto& a : st.invocation->args) ex(a, in);
                            for (const auto& [n, a] : st.invocation->named) ex(a, in);
                        }
                        sx(st.body, in);
                        sx(st.otherwise, in);
                    }
                };
                sx(f.body, false);
            }
        }
        for (const auto& [var, by] : uses) {
            if (found.count(var)) continue;  // (already reported, with its schedule)
            std::optional<std::string> pair;
            for (auto i = by.begin(); i != by.end() && !pair; ++i)
                for (auto j = std::next(i); j != by.end() && !pair; ++j)
                    for (const Use& a : i->second)
                        for (const Use& b : j->second)
                            if (!pair && (a.write || b.write) && !(a.guarded && b.guarded))
                                pair = a.fn + (a.write ? " writes" : " reads") + " it" + (a.guarded ? " (in a critical section)" : "") + ", " + b.fn +
                                       (b.write ? " writes" : " reads") + " it" + (b.guarded ? " (in a critical section)" : "");
            if (pair)
                rep.races.push_back("race on " + var + ": " + *pair + ", not both in a critical section (no schedule of these runs reaches both: other data may)");
        }
        if (!rep.races.empty())
            rep.errors.push_back(std::to_string(rep.races.size()) + " race(s) on location variables (see the races): the orchestration is refused");
    }
    if (spec.polyadic) {
        gr.polyadic = true;
        add_polyadic(gr, rep.concurrency);
    }
    // the data conditions {c} of the properties: on the whole orchestration's registers
    // a data condition {c} of the logic, on the registers (the registers it reads, in `used`)
    auto bexpr_of = [&](const Cond& cond, std::shared_ptr<std::set<nat>> used) -> mdf::BExpr {
        Builder b{spec, nullptr, {}, [&, used](const Target& t) -> std::optional<nat> {
                      std::optional<nat> x;
                      std::string joined;
                      for (const auto& p : t.path) joined += (joined.empty() ? "" : ".") + p;
                      x = c.regs.find(joined);
                      // S.f.result: the result the function keeps in its local f_result
                      if (!x && t.path.size() == 3 && t.path[2] == "result") x = c.regs.find(t.path[0] + "." + t.path[1] + "_result");
                      // old(X): the ghost of a function, <S>.<f>_old_<X> -- the only one with that suffix
                      if (!x && t.name.rfind("@old:", 0) == 0) {
                          std::string san;
                          for (char ch : t.name.substr(5)) san += (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_') ? ch : '_';
                          const std::string suffix = "_old_" + san;
                          for (std::size_t r = 0; r < c.regs.size(); ++r) {
                              const auto& n = c.regs[r].name;
                              if (n.size() > suffix.size() && n.compare(n.size() - suffix.size(), suffix.size(), suffix) == 0) {
                                  if (x) throw std::invalid_argument("old(" + t.name.substr(5) + "): kept by more than one function");
                                  x = r;
                              }
                          }
                      }
                      if (!x && t.path.size() == 2)  // user.result, user.parameter
                          for (const auto& cl : arch.clients())
                              if (cl.name == t.path[0]) {
                                  if (t.path[1] == "result") x = cl.result;
                                  for (const auto& sv : spec.services)
                                      for (const auto& f : sv.functions)
                                          if (sv.name == cl.component && f.name == cl.function)
                                              for (std::size_t k = 0; k < f.params.size() && k < cl.args.size(); ++k)
                                                  if (f.params[k].name == t.path[1]) x = cl.args[k];
                              }
                      if (x) used->insert(*x);
                      return x;
                  }};
        return b.cond(Scope{nullptr, {}}, cond);
    };
    gr.atom = [&](const Cond& cond) {
        auto used = std::make_shared<std::set<nat>>();
        const mdf::BExpr be = bexpr_of(cond, used);
        const auto* stores = &gr.stores;
        return Condition{to_string(cond), [be, used, stores](size_t q) {
                             const mdf::Store& st = *(*stores)[q];
                             for (nat x : *used)
                                 if (!st.contains(x)) return false;  // a variable without a value: the condition does not hold
                             return mdf::eval(be, st).value;
                         }};
    };
    rep.states = g.states.size();
    rep.transitions = g.lts.R.size();
    for (bool a : gr.aborted) rep.aborted += a;
    std::set<std::string> abort_reasons;  // (each aborted configuration's reason, once)
    for (std::size_t q = 0; q < g.states.size(); ++q)
        if (gr.aborted[q]) abort_reasons.insert(g.states[q]->term.key.substr(std::string("⊥ aborted: ").size()));
    // deadlocks in these runs: a final configuration, not aborted, where an
    // intent has not finished (its event @<intent>.done is still to come)
    for (std::size_t q = 0; q < g.states.size() && rep.deadlock_free; ++q) {
        if (!gr.succ[q].empty() || gr.aborted[q]) continue;
        const std::string key = amb::show(g.states[q]->term);
        for (const auto& n : c.clients)
            if (key.find("@" + n + ".done") != std::string::npos) {
                rep.deadlock_free = false;
                const auto t = trace_to(gr, gr.initial, [&](std::size_t k) { return k == q; }, [](std::size_t) { return true; });
                rep.errors.push_back("deadlock in the runs of the intents: " + n + " waits forever, after " + show_trace(*t));
                break;
            }
    }
    // the answers
    for (const auto& i : spec.intents) {
        IntentCertificate ic;
        ic.intent = i.name;
        ic.entry = i.service + "." + i.function;
        std::set<std::string> outs;
        for (const auto& cl : arch.clients())
            if (cl.name == i.name && cl.result)
                for (std::size_t q = 0; q < g.states.size(); ++q)
                    if (gr.succ[q].empty() && !gr.aborted[q]) {
                        const auto& st = g.states[q]->store;
                        outs.insert(st.contains(*cl.result) ? st.at(*cl.result).to_string() : "-");
                    }
        ic.outputs.assign(outs.begin(), outs.end());
        rep.intents.push_back(ic);
    }

    // pathways: HML formulas on the same runs
    for (const auto& w : spec.pathways) {
        const Hml f = w.formula();
        const PropertyResult pr = checked(gr, w.to_string(), f);
        rep.pathways.push_back(PathwayResult{w.to_string(), f.to_string(), pr.holds, pr.detail});
    }

    // properties
    rep.properties_hold = true;
    for (const auto& p : spec.properties) {
        const PropertyResult r = p.deadlockfree
            ? PropertyResult{p.name, "deadlockfree", rep.deadlock_free, rep.deadlock_free ? "" : "a deadlock is reachable"}
            : checked(gr, p.name, p.formula);
        rep.properties_hold = rep.properties_hold && r.holds;
        rep.properties.push_back(r);
    }

    // ---------------------------------------------------------------- for every value of the parameters
    // The clients are parametric use cases: the orchestration is verified for every value of their
    // arguments in their contracts at once (spec/symbolic.hpp), not only for the data written.
    if (opt.parametric_max_states > 0) {
        std::vector<Cond> conds;
        std::function<void(const Hml&)> collect = [&](const Hml& h) {
            if (h.kind == Hml::Kind::data) conds.push_back(h.data);
            for (const auto& d : h.args)  // a Declare clause's conditions on its activities
                if (d.where) conds.push_back(*d.where);
            for (const auto& k : h.kids) collect(k);
        };
        for (const auto& p : spec.properties)
            if (!p.deadlockfree) collect(p.formula);
        for (const auto& w : spec.pathways) collect(w.formula());
        std::vector<mdf::BExpr> atoms;
        for (const auto& cd : conds) {
            try {
                atoms.push_back(bexpr_of(cd, std::make_shared<std::set<nat>>()));
            } catch (const std::exception&) {
            }
        }
        // the instances: the clients' arguments within their contracts (data outside is refused by the
        // form, not a run); the real ones are not tightened to integers
        std::vector<poly::Constraint> assume;
        std::set<nat> reals;
        for (const auto& in : spec.intents)
            for (const auto& sv : spec.services)
                for (const auto& f : sv.functions) {
                    if (sv.name != in.service || f.name != in.function) continue;
                    for (std::size_t k = 0; k < f.params.size(); ++k) {
                        const std::string reg = "client_" + in.name + ".arg" + std::to_string(k + 1);
                        const auto x = c.regs.find(reg);
                        if (x && f.params[k].type != onto::NativeType::INTEGER) reals.insert(*x);
                        for (const auto& ci : f.contract) {
                            if (ci.kind != ContractItem::Kind::requires_ || ci.name != f.params[k].name) continue;
                            const std::string v = "$" + reg;
                            if (ci.range.lo().finite())
                                assume.push_back(poly::Constraint{poly::Linear{{{v, poly::Q(-1)}}, ci.range.lo().value}, ci.range.lo().open});
                            if (ci.range.hi().finite())
                                assume.push_back(poly::Constraint{poly::Linear{{{v, poly::Q(1)}}, poly::Q(0) - ci.range.hi().value}, ci.range.hi().open});
                        }
                    }
                }
        const auto t0 = std::chrono::steady_clock::now();
        const sym::Lts sl = sym::explore(c.system, c.defs, c.regs, red, atoms, opt.parametric_max_states, reals, assume, opt.parametric_seconds);
        if (std::getenv("ORCH_TIMING"))
            std::cerr << "parametric exploration: " << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << " s, "
                      << sl.states.size() << " states\n";
        rep.parametric_states = sl.states.size();
        rep.parametric_transitions = sl.edges.size();
        rep.parametric_complete = sl.complete;
        for (const auto& a : sl.approximations) rep.parametric_notes.push_back("over-approximated (not linear): " + a);
        Graph sg;
        sg.initial = sl.initial;
        sg.succ.resize(sl.states.size());
        sg.aborted.resize(sl.states.size());
        sg.equations = gr.equations;
        sg.polyadic = gr.polyadic;
        std::unordered_set<Rel> rels;
        for (const auto& e : sl.edges) {
            sg.succ[e.src].emplace_back(e.label, e.dst);
            rels.insert(Rel(e.src, e.label, e.dst));
        }
        for (auto& v : sg.succ) std::sort(v.begin(), v.end());
        for (std::size_t q = 0; q < sl.states.size(); ++q) sg.aborted[q] = sl.states[q].aborted;
        sg.lts = std::make_shared<LTS>(rels);
        for (std::size_t q = 0; q < sl.states.size(); ++q) sg.lts->Q.insert(q);
        sg.atom = [&](const Cond& cond) {
            const mdf::BExpr be = bexpr_of(cond, std::make_shared<std::set<nat>>());
            const auto* L = &sl;
            return Condition{to_string(cond), [be, L](size_t q) { return sym::holds(L->states[q], be).value_or(false); }};
        };
        // a run to a state (its steps, breadth first: the shortest), through the states allowed; its
        // instance: the conjunction of its steps' conditions (the ones the fold forgot included)
        std::vector<std::vector<std::size_t>> out_e(sl.states.size());
        for (std::size_t i = 0; i < sl.edges.size(); ++i) out_e[sl.edges[i].src].push_back(i);
        auto run_to = [&](const std::function<bool(std::size_t)>& stop,
                          const std::function<bool(std::size_t)>& through) -> std::optional<std::vector<std::size_t>> {
            std::vector<long> by(sl.states.size(), -2);
            std::deque<std::size_t> todo{sl.initial};
            by[sl.initial] = -1;
            while (!todo.empty()) {
                const std::size_t q = todo.front();
                todo.pop_front();
                if (stop(q)) {
                    std::vector<std::size_t> steps;
                    for (long k = static_cast<long>(q); by[k] >= 0; k = static_cast<long>(sl.edges[by[k]].src)) steps.push_back(by[k]);
                    std::reverse(steps.begin(), steps.end());
                    return steps;
                }
                if (!through(q)) continue;
                for (std::size_t i : out_e[q])
                    if (by[sl.edges[i].dst] == -2) {
                        by[sl.edges[i].dst] = static_cast<long>(i);
                        todo.push_back(sl.edges[i].dst);
                    }
            }
            return std::nullopt;
        };
        auto fail = [&](const std::string& what, std::size_t q) {
            const auto r = run_to([q](std::size_t k) { return k == q; }, [](std::size_t) { return true; });
            const std::string w = r ? sym::witness(sl, *r) : sym::witness(sl.states[q]);
            rep.parametric_errors.push_back(what + (w.empty() ? "" : " -- for instance with " + w));
        };
        // aborts: an error of the orchestration for the instances reaching them
        for (std::size_t q = 0; q < sl.states.size() && rep.parametric_errors.size() < 3; ++q)
            if (sl.states[q].aborted) {
                const auto t = trace_to(sg, sg.initial, [&](std::size_t k) { return k == q; }, [](std::size_t) { return true; });
                fail("a run aborts" + (t ? ", after " + show_trace(*t) : std::string()), q);
                break;
            }
        // deadlocks (on an incomplete exploration, a state whose successors were cut off is no
        // deadlock, nor the end of a run: only the aborts reached are certain errors there)
        for (std::size_t q = 0; sl.complete && q < sl.states.size(); ++q) {
            if (!sg.succ[q].empty() || sg.aborted[q]) continue;
            const std::string key = amb::show(*sl.states[q].term);
            bool stuck = false;
            for (const auto& n : c.clients) stuck = stuck || key.find("@" + n + ".done") != std::string::npos;
            if (stuck) {
                fail("a deadlock", q);
                break;
            }
        }
        // the properties and pathways, on the same parametric runs -- modulo divergence-preserving
        // branching bisimilarity: a step is τ unless a formula names it (or it aborts), a state's
        // label is the valuation of the formulas' atoms (and whether it aborted); the formulas
        // (always, eventually, possibly, boxes and diamonds on the steps they name) do not tell
        // branching bisimilar states apart.  A Declare clause or an equations block: on the runs.
        bool stutter_free = spec.equations.empty();
        std::vector<ActionSpec> named;
        std::function<void(const Hml&)> names_of = [&](const Hml& h) {
            if (h.kind == Hml::Kind::declare || h.kind == Hml::Kind::var) stutter_free = false;
            for (const auto& a : h.actions) named.push_back(a);
            for (const auto& k : h.kids) names_of(k);
        };
        for (const auto& p : spec.properties)
            if (!p.deadlockfree) names_of(p.formula);
        for (const auto& w : spec.pathways) names_of(w.formula());
        Graph qg;
        std::vector<std::vector<std::size_t>> members;  // of each class
        std::vector<std::size_t> qcls;                  // the class of each state
        const Graph* G = &sg;
        if (stutter_free && sl.complete && !std::getenv("ORCH_NO_QUOTIENT")) {
            std::vector<std::string> labels;
            std::unordered_map<std::string, std::size_t> lid;
            std::vector<bisim::Edge> es;
            for (const auto& e : sl.edges) {
                auto [it, fresh] = lid.emplace(e.label, labels.size());
                if (fresh) labels.push_back(e.label);
                bool vis = e.label.find("@abort") != std::string::npos;
                for (const auto& a : named) vis = vis || a.matches(e.label);
                es.push_back(bisim::Edge{e.src, e.dst, it->second, !vis});
            }
            std::vector<std::uint64_t> lab(sl.states.size());
            std::map<std::vector<int>, std::uint64_t> vals;
            for (std::size_t q = 0; q < sl.states.size(); ++q) {
                std::vector<int> v{sl.states[q].aborted ? 1 : 0};
                for (const auto& b : atoms) {
                    const auto h = sym::holds(sl.states[q], b);
                    v.push_back(h ? (*h ? 1 : 0) : 2);
                }
                lab[q] = vals.emplace(v, vals.size()).first->second;
            }
            const bisim::Quotient Q = bisim::branching(sl.states.size(), es, lab, sl.initial);
            qcls = Q.cls;
            members.assign(Q.classes, {});
            for (std::size_t q = 0; q < sl.states.size(); ++q) members[Q.cls[q]].push_back(q);
            qg.initial = Q.initial;
            qg.succ.resize(Q.classes);
            qg.aborted.resize(Q.classes);
            qg.equations = gr.equations;
            qg.polyadic = gr.polyadic;
            std::unordered_set<Rel> qrels;
            for (const auto& e : Q.edges) {
                const std::string l = e.tau ? std::string("τ") : labels[e.label];
                qg.succ[e.src].emplace_back(l, e.dst);
                qrels.insert(Rel(e.src, l, e.dst));
            }
            for (std::size_t k = 0; k < Q.classes; ++k) {
                if (Q.divergent[k]) {  // an infinite run of inert steps: a τ-loop
                    qg.succ[k].emplace_back("τ", k);
                    qrels.insert(Rel(k, "τ", k));
                }
                qg.aborted[k] = sl.states[members[k][0]].aborted;
            }
            for (auto& v : qg.succ) {
                std::sort(v.begin(), v.end());
                v.erase(std::unique(v.begin(), v.end()), v.end());
            }
            qg.lts = std::make_shared<LTS>(qrels);
            for (std::size_t k = 0; k < Q.classes; ++k) qg.lts->Q.insert(k);
            qg.atom = [&](const Cond& cond) {
                const mdf::BExpr be = bexpr_of(cond, std::make_shared<std::set<nat>>());
                const auto* L = &sl;
                const auto* M = &members;
                return Condition{to_string(cond), [be, L, M](size_t k) { return sym::holds(L->states[(*M)[k][0]], be).value_or(false); }};
            };
            G = &qg;
            rep.parametric_quotient = Q.classes;
            if (std::getenv("ORCH_TIMING"))
                std::cerr << "branching quotient: " << sl.states.size() << " -> " << Q.classes << " states, " << Q.edges.size()
                          << " steps, " << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << " s\n";
        }
        // an instance where a formula fails: the failing state with the most specific path condition
        std::string last_run;
        auto instance = [&](const Hml& f) -> std::string {
            // where it fails: an `always`, at a state where its condition is false; otherwise at the end
            // of a run that never satisfied it -- a run of the states where the formula is false
            const Graph& g = *G;
            const std::vector<bool> v = sat(g, f);
            const std::vector<bool> inner = f.kind == Hml::Kind::always && !f.kids.empty() ? sat(g, f.kids[0]) : std::vector<bool>{};
            auto cl = [&](std::size_t q) { return G == &qg ? qcls[q] : q; };
            last_run.clear();
            if (v.empty() || v[cl(sl.initial)]) return "";
            const auto r = run_to(
                [&](std::size_t q) { return !v[cl(q)] && (inner.empty() ? out_e[q].empty() : !inner[cl(q)]); },
                [&](std::size_t q) { return !v[cl(q)]; });
            if (!r) return "";
            const std::string w = sym::witness(sl, *r);
            last_run.clear();
            const std::size_t from = r->size() > 12 ? r->size() - 12 : 0;
            if (from) last_run = "… (" + std::to_string(from) + " steps) ";
            for (std::size_t k = from; k < r->size(); ++k) last_run += (k > from ? " · " : "") + sl.edges[(*r)[k]].label;
            return w.empty() ? "" : " -- for instance with " + w;
        };
        // the detail of a failure: its explanation, with the run on the parametric runs (not the classes')
        auto detail = [&](const std::string& d) {
            if (last_run.empty()) return d;
            const auto k = d.find(": ");
            return (k == std::string::npos ? d : d.substr(0, k)) + ": " + last_run;
        };
        // a formula on the polyadic steps (together): those are found on the runs of the data written
        // (their concurrency analysis), not on the parametric runs -- checked there only
        std::function<bool(const Hml&)> polyadic_formula = [&](const Hml& h) {
            for (const auto& a : h.actions)
                if (a.kind == ActionSpec::Kind::together) return true;
            for (const auto& d : h.args)
                if (d.action.kind == ActionSpec::Kind::together) return true;
            for (const auto& k : h.kids)
                if (polyadic_formula(k)) return true;
            return false;
        };
        // what the parametric runs over-approximate (a function of a parameter as a fresh symbol)
        // makes a failure there no counterexample: the failing state may be no state of the system.
        // Such a property is not proven, rather than refuted (the runs of the intents decide it on
        // their data, exactly)
        std::string approximated;
        for (const auto& a : sl.approximations) approximated += (approximated.empty() ? "" : ", ") + a;
        auto refuted = [&](const std::string& what) {
            if (approximated.empty()) {
                rep.parametric_errors.push_back(what);
                return;
            }
            rep.parametric_unknown.push_back(what.substr(0, what.find(" fails for some data")) +
                                             ": not proven for every value (the parametric runs over-approximate " + approximated +
                                             "; their counterexample may be no run of the system)");
        };
        for (const auto& p : spec.properties) {
            if (p.deadlockfree) continue;
            if (polyadic_formula(p.formula)) {
                rep.parametric_notes.push_back("property " + p.name + ": on polyadic steps -- checked on the runs of the data written");
                continue;
            }
            if (!sl.complete) {
                // an invariant on the data: a reachable state breaking it is a counterexample whatever
                // the states not explored
                if (p.formula.kind != Hml::Kind::always || p.formula.kids.size() != 1 || p.formula.kids[0].kind != Hml::Kind::data) continue;
                std::optional<mdf::BExpr> be;
                try {
                    be = bexpr_of(p.formula.kids[0].data, std::make_shared<std::set<nat>>());
                } catch (const std::exception&) {
                    continue;
                }
                const auto r = run_to([&](std::size_t q) { return sym::holds(sl.states[q], *be) == std::optional<bool>(false); },
                                      [](std::size_t) { return true; });
                if (r) {
                    const std::string w = sym::witness(sl, *r);
                    refuted("property " + p.name + " fails for some data in the contracts" + (w.empty() ? "" : " -- for instance with " + w) +
                            ": a reachable state breaks it");
                }
                continue;
            }
            const PropertyResult r = checked(*G, p.name, p.formula);
            if (!r.holds) {
                std::string i;
                try {
                    i = instance(p.formula);
                } catch (const std::exception&) {  // (its explanation is the check's)
                }
                refuted("property " + p.name + " fails for some data in the contracts" + i + ": " + detail(r.detail));
            }
        }
        for (const auto& w : spec.pathways) {
            if (!sl.complete) continue;
            const PropertyResult r = checked(*G, w.to_string(), w.formula());
            if (!r.holds) {
                std::string i;
                try {
                    i = instance(w.formula());
                } catch (const std::exception&) {
                }
                refuted("pathway " + w.to_string() + " fails for some data in the contracts" + i + ": " + detail(r.detail));
            }
        }
        if (std::getenv("ORCH_TIMING"))
            std::cerr << "parametric checks done: " << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << " s\n";
        rep.parametric_verified = sl.complete && rep.parametric_errors.empty() && rep.parametric_unknown.empty();
        for (const auto& e : rep.parametric_errors) rep.errors.push_back("for every value of the parameters: " + e);
        if (!sl.complete)
            rep.parametric_notes.push_back("the parametric runs exceed " + std::to_string(opt.parametric_max_states) + " states or " +
                                           fmt(opt.parametric_seconds) + " s: verified for the data given only (and every invariant on the states reached)");
    }

    bool pathways_hold = true;
    for (const auto& w : rep.pathways) pathways_hold = pathways_hold && w.holds;
    if (rep.tbox.present) {
        for (const auto& e : rep.tbox.errors) rep.errors.push_back("TBox: " + e);
        if (rep.tbox.errors.empty() && !rep.tbox.consistent) rep.errors.push_back("TBox: no finite model");
        for (const auto& [t, h] : rep.tbox.entailments)
            if (!h) rep.errors.push_back("TBox: not entailed: " + t);
    }
    const bool tbox_ok = !rep.tbox.present || (rep.tbox.errors.empty() && rep.tbox.consistent &&
                                               std::all_of(rep.tbox.entailments.begin(), rep.tbox.entailments.end(),
                                                           [](const auto& e) { return e.second; }));
    if (rep.aborted) {
        std::string why;
        for (const auto& r : abort_reasons) why += (why.empty() ? "" : "; ") + r;
        rep.errors.push_back("some runs of the intents abort (" + std::to_string(rep.aborted) + " final configurations): " + why);
    }
    rep.certified = tbox_ok && rep.aborted == 0 && rep.composed && rep.verified && rep.deadlock_free && rep.properties_hold && pathways_hold && g.complete &&
                    rep.races.empty() && rep.parametric_errors.empty();
    if (opt.export_lts) rep.lts = export_lts(g, gr, c.regs, spec);
    // the functions and the clients as parametric automata (registers, transactions): from the code
    rep.parametric = parametric_lts(spec, rep);
    // the runs the IDE draws: the same (verified, reduced) LTS, its chains of plain steps merged
    if (rep.lts) {
        rep.compact = compress(*rep.lts);
        rep.compact_states = rep.compact->stores.size();
        rep.compact_transitions = rep.compact->edges.size();
    }
    if (!rep.certified) return rep;

    // ---------------------------------------------------------------- certification
    for (const auto& [f, fc] : c.costs)
    {
        rep.functions.push_back(FunctionCertificate{f, amb::cost::show(fc.formula), fc.big_o, fc.worst, fc.notes,
                                                    fc.messages ? amb::cost::show(fc.messages) : "0", fc.messages_big_o, fc.messages_worst});
        rep.function_costs[f] = fc.formula;
    }
    const double tariff = spec.tariff ? spec.tariff->to_double() : 0;
    for (auto& ic : rep.intents) {
        const auto& cc = c.client_costs.at(ic.intent);
        ic.formula = amb::cost::show(cc.formula);
        ic.big_o = cc.big_o;
        ic.worst = cc.worst;
        const Intent* intent = nullptr;
        for (const auto& i : spec.intents)
            if (i.name == ic.intent) intent = &i;
        std::map<std::string, double> env;
        for (const auto& cl : arch.clients())
            if (cl.name == ic.intent) {
                if (cl.args.size() != intent->data.size())
                    throw std::invalid_argument("intent " + ic.intent + ": " + std::to_string(intent->data.size()) + " value(s) for " +
                                                std::to_string(cl.args.size()) + " parameter(s)");
                for (std::size_t k = 0; k < cl.args.size(); ++k) env[c.regs[cl.args[k]].name] = intent->data[k].to_double();
            }
        ic.bound = amb::cost::eval(cc.formula, env);
        if (cc.messages) {
            ic.messages = amb::cost::show(cc.messages);
            ic.messages_big_o = cc.messages_big_o;
            ic.messages_worst = cc.messages_worst;
            ic.messages_bound = amb::cost::eval(cc.messages, env);
        }
        // shown in the entry function's parameter names (client_u.arg1 ↦ items)
        const FunctionDecl* entry = nullptr;
        for (const auto& sv : spec.services)
            for (const auto& f : sv.functions)
                if (sv.name == intent->service && f.name == intent->function) entry = &f;
        std::vector<std::pair<std::string, std::string>> rename;
        for (const auto& cl : arch.clients())
            if (cl.name == ic.intent && entry)
                for (std::size_t k = 0; k < cl.args.size() && k < entry->params.size(); ++k)
                    rename.emplace_back(c.regs[cl.args[k]].name, entry->params[k].name);
        std::sort(rename.begin(), rename.end(), [](const auto& a, const auto& b) { return a.first.size() > b.first.size(); });
        for (auto* text : {&ic.formula, &ic.big_o, &ic.messages, &ic.messages_big_o})
            for (const auto& [from, to] : rename)
                for (auto at = text->find(from); at != std::string::npos; at = text->find(from, at + to.size()))
                    text->replace(at, from.size(), to);
        // measured: the run of this intent alone
        // (the deployed specification: its probes resolved, its dead code eliminated -- what the bound is of)
        const Specification& dep = rep.deployed ? *rep.deployed : spec;
        S::ServiceArchitecture s1(*emb);
        if (dep.threshold) s1.max_cost(*dep.threshold);
        Builder b1{dep, &s1, {}, {}};
        b1.build({ic.intent});
        const A::Compiled c1 = s1.lower().compile(copt);
        auto g1 = amb::concrete_lts(c1.system, c1.defs, c1.regs, inputs_of(spec, {ic.intent}), opt.max_states, {}, [&] {
            if (!opt.reduce) return amb::Options{};
            amb::Options o = reduction_of(spec, c1.regs);
            o.reduce_local_choices = std::all_of(c1.costs.begin(), c1.costs.end(), [](const auto& fc) { return amb::cost::finite(fc.second.formula); });
            return o;
        }());
        const Graph gr1 = graph_of(g1);
        const auto [lo, hi] = run_lengths(gr1);
        ic.measured_min = lo;
        ic.measured_max = hi;
        // the messages of the run: its edges that deliver a request or a reply to another location
        const auto [mlo, mhi] = run_lengths(gr1, message_weight);
        ic.messages_measured_min = mlo;
        ic.messages_measured_max = mhi;
        if (static_cast<double>(mhi) > ic.messages_bound) {
            rep.certified = false;
            rep.errors.push_back("certification failed: " + ic.intent + " measured " + std::to_string(mhi) + " messages above the bound " +
                                 fmt(ic.messages_bound));
        }
        if (static_cast<double>(hi) > ic.bound) {
            rep.certified = false;
            rep.errors.push_back("certification failed: " + ic.intent + " measured " + std::to_string(hi) + " steps above the bound " +
                                 fmt(ic.bound));
        }
        ic.fee = tariff * ic.bound;
        ic.fee_worst = tariff * ic.worst;
    }
    return rep;
}

}  // namespace

}  // namespace spec
