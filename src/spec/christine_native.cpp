// formallogic -- Christine's extracted programs as native C++ (spec::chr::structured_cpp).
//
// The program's variables carry no types (types are erased by the extraction); they are inferred
// back, first order: a value is a word (a Peano number, an enumeration's index, a proof), a node of
// one general inductive type, or -- where two types meet (a field of a type parameter, a list of
// numbers and a list of trees in one program) -- a boxed value.  The least solution of the flows
// (arguments into parameters, fields into the variables of a case, the cases into the match) is
// computed by iteration to a fixpoint; a variable nothing flows into is a word.
// GNU GPL v3 or later (see COPYING).
#include <cmath>
#include <map>
#include <set>
#include <sstream>

#include "spec/christine.hpp"

namespace spec::chr {

namespace {

std::string short_of(const std::string& n) { return n.substr(n.rfind('.') == std::string::npos ? 0 : n.rfind('.') + 1); }
std::string ident(const std::string& s) {
    std::string o;
    for (char c : s) o += (std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_';
    if (o.empty() || std::isdigit(static_cast<unsigned char>(o[0]))) o = "x" + o;
    return o;
}

struct Ty {
    enum class K { unknown, word, node, any };
    K k = K::unknown;
    int ind = -1;
    bool operator==(const Ty&) const = default;
};
Ty word() { return {Ty::K::word, -1}; }
Ty any() { return {Ty::K::any, -1}; }
Ty join(const Ty& a, const Ty& b) {
    if (a.k == Ty::K::unknown) return b;
    if (b.k == Ty::K::unknown || a == b) return a;
    return any();
}

class Gen {
public:
    Gen(const Program& p, const std::string& entry) : p_(p), entry_(entry) {}

    std::string run() {
        infer();
        std::ostringstream o;
        const std::string ns = entry_ + "_chr";
        o << "namespace " << ns << " {\nusing orch::Ctx;\nusing orch::Number;\nusing orch::chr::W;\nusing orch::chr::Any;\n";
        types(o);
        boundary(o);
        // the functions, declared first (they may call each other)
        for (std::size_t f = 0; f < p_.funs.size(); ++f) o << signature(f) << ";\n";
        for (std::size_t f = 0; f < p_.funs.size(); ++f) function(o, f);
        o << "}  // namespace " << ns << "\n";
        // the entry
        o << "Number " << entry_ << "(Ctx& ctx, std::vector<Number> args) {\n";
        if (p_.proposition) {
            o << "  (void)ctx;\n  (void)args;\n  return Number(1);   // a proposition: its proof is erased\n}\n";
            return o.str();
        }
        o << "  while (args.size() < " << p_.funs[0].params.size() << ") args.push_back(Number(0));\n";
        o << "  try {\n";
        std::string as;
        for (std::size_t i = 0; i < p_.funs[0].params.size(); ++i) as += ", " + from_number("args[" + std::to_string(i) + "]", var_ty(0, p_.funs[0].params[i]), ns + "::");
        o << "    return " << to_number(ns + "::f0(ctx" + as + ")", res_[0], ns + "::") << ";\n";
        o << "  } catch (const orch::chr::Inadmissible& e) {\n    ctx.error(std::string(\"" << ident(p_.entry_name) << ": \") + e.what());\n    return Number(0);\n  }\n}\n";
        return o.str();
    }

private:
    const Program& p_;
    std::string entry_;
    std::map<std::pair<std::size_t, std::string>, Ty> vars_;
    std::vector<Ty> res_;
    bool changed_ = false;
    int fresh_ = 0;

    // ---------------------------------------------------------------- types

    const Ind& ind(int i) const { return p_.inds[static_cast<std::size_t>(i)]; }
    Ty of_ind(int i) const {
        if (i < 0) return any();
        return ind(i).enc == Ind::Enc::general ? Ty{Ty::K::node, i} : word();
    }
    /// the declared type of the k-th kept field of a constructor
    Ty field(int i, int c, std::size_t k) const {
        const auto& C = ind(i).ctors[static_cast<std::size_t>(c)];
        std::size_t kept = 0;
        for (std::size_t a = 0; a < C.args.size(); ++a) {
            if (C.args[a] == 'e') continue;
            if (kept++ == k) return C.args[a] == 'r' ? of_ind(i) : of_ind(a < C.fields.size() ? C.fields[a] : -1);
        }
        return any();
    }
    Ty& var_ref(std::size_t f, const std::string& x) { return vars_[{f, x}]; }
    Ty var_ty(std::size_t f, const std::string& x) const {
        auto it = vars_.find({f, x});
        return it == vars_.end() || it->second.k == Ty::K::unknown ? word() : it->second;
    }
    void flow(Ty& into, const Ty& t) {
        const Ty j = join(into, t);
        if (!(j == into)) {
            into = j;
            changed_ = true;
        }
    }

    Ty infer(std::size_t f, const IExpr& e) {
        switch (e.k) {
            case IExpr::K::var: return var_ref(f, e.name);
            case IExpr::K::num:
            case IExpr::K::unit: return word();
            case IExpr::K::ctor:
                for (const auto& a : e.args) infer(f, a);
                return of_ind(e.ind);
            case IExpr::K::call: {
                const Fun& g = p_.funs[static_cast<std::size_t>(e.fun)];
                const bool native = !native_op(g).empty();  // (its parameters are words: converted at the call)
                for (std::size_t i = 0; i < e.args.size() && i < g.params.size(); ++i) {
                    const Ty t = infer(f, e.args[i]);
                    if (!native) flow(var_ref(static_cast<std::size_t>(e.fun), g.params[i]), t);
                }
                return res_[static_cast<std::size_t>(e.fun)];
            }
            case IExpr::K::let: {
                const Ty t = infer(f, e.args[0]);
                flow(var_ref(f, e.name), t);
                return infer(f, e.args[1]);
            }
            case IExpr::K::match: {
                infer(f, e.args[0]);
                Ty r;
                for (const auto& b : e.branches) {
                    for (std::size_t k = 0; k < b.vars.size(); ++k) flow(var_ref(f, b.vars[k]), field(e.ind, b.ctor, k));
                    r = join(r, infer(f, b.body));
                }
                return r;
            }
        }
        return word();
    }

    void infer() {
        res_.assign(p_.funs.size(), Ty{});
        for (std::size_t i = 0; i < p_.funs[0].params.size(); ++i)
            var_ref(0, p_.funs[0].params[i]) = i < p_.param_inds.size() && p_.param_inds[i] >= 0 ? of_ind(p_.param_inds[i]) : any();
        if (p_.result_ind >= 0) res_[0] = of_ind(p_.result_ind);
        for (int round = 0; round < 1000; ++round) {
            changed_ = false;
            for (std::size_t f = 0; f < p_.funs.size(); ++f) {
                if (const std::string op = native_op(p_.funs[f]); !op.empty()) {
                    // (words in, a word or a bool out; binary64: floats in and out)
                    const Ty t = native_float(op) ? of_ind(float_ind()) : word();
                    for (const auto& x : p_.funs[f].params) flow(var_ref(f, x), t);
                    flow(res_[f], t);
                    continue;
                }
                const Ty t = infer(f, p_.funs[f].body);
                flow(res_[f], t);
            }
            if (!changed_) break;
        }
        for (auto& r : res_)
            if (r.k == Ty::K::unknown) r = word();
    }

    std::string tname(int i) const { return "T" + std::to_string(i) + "_" + ident(short_of(ind(i).name)); }
    std::string cname(int i, int c) const { return "C_" + ident(short_of(ind(i).ctors[static_cast<std::size_t>(c)].name)); }
    std::string cpp(const Ty& t) const {
        switch (t.k) {
            case Ty::K::node: return "std::shared_ptr<const " + tname(t.ind) + ">";
            case Ty::K::any: return "Any";
            default: return "W";
        }
    }

    void types(std::ostringstream& o) const {
        for (std::size_t i = 0; i < p_.inds.size(); ++i)
            if (p_.inds[i].enc == Ind::Enc::general) o << "struct " << tname(static_cast<int>(i)) << ";\n";
        for (std::size_t i = 0; i < p_.inds.size(); ++i) {
            const Ind& I = p_.inds[i];
            if (I.enc != Ind::Enc::general) continue;
            const int ii = static_cast<int>(i);
            o << "/// " << I.name << "\nstruct " << tname(ii) << " {\n";
            std::string alts;
            for (std::size_t c = 0; c < I.ctors.size(); ++c) {
                o << "  struct " << cname(ii, static_cast<int>(c)) << " {";
                for (std::size_t k = 0; k < I.ctors[c].kept(); ++k) o << " " << cpp(field(ii, static_cast<int>(c), k)) << " f" << k << ";";
                o << " };\n";
                alts += (alts.empty() ? "" : ", ") + cname(ii, static_cast<int>(c));
            }
            o << "  std::variant<" << alts << "> v;\n};\n";
        }
    }

    // ---------------------------------------------------------------- the boundary

    std::string from_number(const std::string& x, const Ty& t, const std::string& q = "") const {
        switch (t.k) {
            case Ty::K::node: return q + "from_" + std::to_string(t.ind) + "(" + x + ")";
            case Ty::K::any: return q + "from_any(" + x + ")";
            default: return "orch::chr::word(" + x + ")";
        }
    }
    std::string to_number(const std::string& x, const Ty& t, const std::string& q = "") const {
        switch (t.k) {
            case Ty::K::node: return q + "to_" + std::to_string(t.ind) + "(" + x + ")";
            case Ty::K::any: return q + "to_any(" + x + ")";
            default: return "Number(static_cast<long long>(" + x + "))";
        }
    }

    void boundary(std::ostringstream& o) const {
        std::vector<int> gen;
        for (std::size_t i = 0; i < p_.inds.size(); ++i)
            if (p_.inds[i].enc == Ind::Enc::general) gen.push_back(static_cast<int>(i));
        for (int i : gen) o << "std::shared_ptr<const " << tname(i) << "> from_" << i << "(const Number& n);\nNumber to_" << i << "(const std::shared_ptr<const " << tname(i) << ">& v);\n";
        o << "Any from_any(const Number& n);\nNumber to_any(const Any& a);\n";
        for (int i : gen) {
            const Ind& I = ind(i);
            // a value Type.Ctor(fields): the constructor by its tag, each field by its type
            o << "std::shared_ptr<const " << tname(i) << "> from_" << i << "(const Number& n) {\n  const mdf::Data* d = n.data();\n";
            o << "  if (!d) orch::chr::fail(\"the number \" + n.to_string() + \" where a value of " << short_of(I.name) << " is expected\");\n";
            for (std::size_t c = 0; c < I.ctors.size(); ++c) {
                const std::string tag = short_of(I.name) + "." + short_of(I.ctors[c].name);
                const std::size_t k = I.ctors[c].kept();
                o << "  if (d->tag == \"" << tag << "\" && d->fields.size() == " << k << ") return std::make_shared<const " << tname(i) << ">(" << tname(i) << "{"
                  << tname(i) << "::" << cname(i, static_cast<int>(c)) << "{";
                for (std::size_t f = 0; f < k; ++f) o << (f ? ", " : "") << from_number("d->fields[" + std::to_string(f) + "]", field(i, static_cast<int>(c), f));
                o << "}});\n";
            }
            o << "  orch::chr::fail(d->tag + \": not a value of " << short_of(I.name) << "\");\n}\n";
            o << "Number to_" << i << "(const std::shared_ptr<const " << tname(i) << ">& v) {\n  switch (v->v.index()) {\n";
            for (std::size_t c = 0; c < I.ctors.size(); ++c) {
                const std::string tag = short_of(I.name) + "." + short_of(I.ctors[c].name);
                o << "    case " << c << ": {\n      [[maybe_unused]] const auto& x = std::get<" << c << ">(v->v);\n      return orch::make(\"" << tag << "\", {";
                for (std::size_t f = 0; f < I.ctors[c].kept(); ++f) o << (f ? ", " : "") << to_number("x.f" + std::to_string(f), field(i, static_cast<int>(c), f));
                o << "});\n    }\n";
            }
            o << "  }\n  return Number(0);\n}\n";
        }
        o << "Any from_any(const Number& n) {\n  const mdf::Data* d = n.data();\n  if (!d) return Any{orch::chr::word(n), nullptr, -1};\n";
        o << "  const std::string type = d->tag.substr(0, d->tag.rfind('.'));\n";
        for (int i : gen) o << "  if (type == \"" << short_of(ind(i).name) << "\") return Any{0, from_" << i << "(n), " << i << "};\n";
        o << "  orch::chr::fail(d->tag + \": not a value of the program's types\");\n}\n";
        o << "Number to_any(const Any& a) {\n  if (!a.p) return Number(static_cast<long long>(a.n));\n  switch (a.ind) {\n";
        for (int i : gen) o << "    case " << i << ": return to_" << i << "(std::static_pointer_cast<const " << tname(i) << ">(a.p));\n";
        o << "  }\n  return Number(0);\n}\n";
    }

    // ---------------------------------------------------------------- code

    std::string signature(std::size_t f) const {
        std::string s = cpp(res_[f]) + " f" + std::to_string(f) + "(Ctx& ctx";
        for (const auto& x : p_.funs[f].params) s += ", " + cpp(var_ty(f, x)) + " " + vname(x);
        return s + ")";
    }
    static std::string vname(const std::string& x) { return "v_" + ident(x); }

    /// e's type, with the solution
    Ty ty(std::size_t f, const IExpr& e) const {
        switch (e.k) {
            case IExpr::K::var: return var_ty(f, e.name);
            case IExpr::K::num:
            case IExpr::K::unit: return word();
            case IExpr::K::ctor: return of_ind(e.ind);
            case IExpr::K::call: return res_[static_cast<std::size_t>(e.fun)];
            case IExpr::K::let: return ty(f, e.args[1]);
            case IExpr::K::match: {
                Ty r;
                for (const auto& b : e.branches) r = join(r, ty(f, b.body));
                return r.k == Ty::K::unknown ? word() : r;
            }
        }
        return word();
    }

    /// x, of type `from`, as a value of type `to`
    std::string coerce(const std::string& x, const Ty& from0, const Ty& to0) const {
        const Ty from = from0.k == Ty::K::unknown ? word() : from0, to = to0.k == Ty::K::unknown ? word() : to0;
        if (from == to) return x;
        if (to.k == Ty::K::any) return from.k == Ty::K::node ? "Any{0, " + x + ", " + std::to_string(from.ind) + "}" : "Any{" + x + ", nullptr, -1}";
        if (from.k == Ty::K::any) return to.k == Ty::K::node ? "orch::chr::unbox<" + tname(to.ind) + ">(" + x + ", " + std::to_string(to.ind) + ")" : "orch::chr::unbox_word(" + x + ")";
        return "(orch::chr::fail(\"a value of another type\"), " + cpp(to) + "{})";
    }

    struct Out {
        std::ostringstream& o;
        void line(int d, const std::string& s) { o << std::string(2 * static_cast<std::size_t>(d), ' ') << s << "\n"; }
    };

    /// e as a C++ expression of type `want` (a match or a let: computed first, into a variable)
    std::string expr(Out& out, std::size_t f, const IExpr& e, const Ty& want, int d) {
        switch (e.k) {
            case IExpr::K::var: return coerce(vname(e.name), var_ty(f, e.name), want);
            case IExpr::K::num: {
                const auto v = e.value.to_ll();
                if (!v || *v < 0) throw std::invalid_argument("the numeral " + e.value.to_string() + " is not a 64-bit natural");
                return coerce("W(" + std::to_string(*v) + ")", word(), want);
            }
            case IExpr::K::unit: return coerce("W(1)", word(), want);
            case IExpr::K::ctor: {
                const Ind& I = ind(e.ind);
                std::string v;
                switch (I.enc) {
                    case Ind::Enc::peano: v = e.args.empty() ? "W(0)" : "orch::chr::succ(" + expr(out, f, e.args[0], word(), d) + ")"; break;
                    case Ind::Enc::enumeration: v = "W(" + std::to_string(e.ctor) + ")"; break;
                    case Ind::Enc::proposition: v = "W(1)"; break;
                    case Ind::Enc::general: {
                        std::string as;
                        for (std::size_t k = 0; k < e.args.size(); ++k) as += (k ? ", " : "") + expr(out, f, e.args[k], field(e.ind, e.ctor, k), d);
                        v = "std::make_shared<const " + tname(e.ind) + ">(" + tname(e.ind) + "{" + tname(e.ind) + "::" + cname(e.ind, e.ctor) + "{" + as + "}})";
                        break;
                    }
                }
                return coerce(v, of_ind(e.ind), want);
            }
            case IExpr::K::call: {
                const std::size_t g = static_cast<std::size_t>(e.fun);
                std::string as;
                for (std::size_t k = 0; k < e.args.size(); ++k) as += ", " + expr(out, f, e.args[k], var_ty(g, p_.funs[g].params[k]), d);
                return coerce("f" + std::to_string(g) + "(ctx" + as + ")", res_[g], want);
            }
            default: {
                const std::string t = "t" + std::to_string(++fresh_);
                const Ty tt = ty(f, e);
                out.line(d, cpp(tt) + " " + t + "{};");
                stmts(out, f, e, tt, d, t);
                return coerce(t, tt, want);
            }
        }
    }

    /// e computed into `into` (of type `want`), or returned ("")
    void stmts(Out& out, std::size_t f, const IExpr& e, const Ty& want, int d, const std::string& into) {
        auto done = [&](const std::string& v) { out.line(d, into.empty() ? "return " + v + ";" : into + " = " + v + ";"); };
        if (e.k == IExpr::K::let) {
            out.line(d, "{");
            out.line(d + 1, cpp(var_ty(f, e.name)) + " " + vname(e.name) + " = " + expr(out, f, e.args[0], var_ty(f, e.name), d + 1) + ";");
            stmts(out, f, e.args[1], want, d + 1, into);
            out.line(d, "}");
            return;
        }
        if (e.k != IExpr::K::match) {
            done(expr(out, f, e, want, d));
            return;
        }
        const Ind& I = ind(e.ind);
        const std::string s = "s" + std::to_string(++fresh_);
        const Ty st = I.enc == Ind::Enc::general ? Ty{Ty::K::node, e.ind} : word();
        out.line(d, "{");
        out.line(d + 1, "const " + cpp(st) + " " + s + " = " + expr(out, f, e.args[0], st, d + 1) + ";");
        out.line(d + 1, "ctx.steps += 1;");
        const std::string sel = I.enc == Ind::Enc::general ? s + "->v.index()" : I.enc == Ind::Enc::peano ? "(" + s + " == 0 ? 0 : 1)" : s;
        out.line(d + 1, "switch (" + sel + ") {");
        for (const auto& b : e.branches) {
            out.line(d + 2, "case " + std::to_string(b.ctor) + ": {");
            if (I.enc == Ind::Enc::peano && !b.vars.empty()) out.line(d + 3, cpp(var_ty(f, b.vars[0])) + " " + vname(b.vars[0]) + " = " + coerce(s + " - 1", word(), var_ty(f, b.vars[0])) + ";");
            if (I.enc == Ind::Enc::general) {
                const std::string c = "c" + std::to_string(++fresh_);
                out.line(d + 3, "[[maybe_unused]] const auto& " + c + " = std::get<" + std::to_string(b.ctor) + ">(" + s + "->v);");
                for (std::size_t k = 0; k < b.vars.size(); ++k)
                    out.line(d + 3, cpp(var_ty(f, b.vars[k])) + " " + vname(b.vars[k]) + " = " + coerce(c + ".f" + std::to_string(k), field(e.ind, b.ctor, k), var_ty(f, b.vars[k])) + ";");
            }
            stmts(out, f, b.body, want, d + 3, into);
            if (!into.empty()) out.line(d + 3, "break;");
            out.line(d + 2, "}");
        }
        out.line(d + 2, "default: orch::chr::fail(\"no case for the constructor\");");
        out.line(d + 1, "}");
        out.line(d, "}");
    }

    void function(std::ostringstream& o, std::size_t f) {
        const Fun& fn = p_.funs[f];
        o << signature(f) << " {   // " << fn.name << "\n  ctx.steps += 1;\n";
        Out out{o};
        const std::string op = native_op(fn);
        if (native_float(op)) {
            // Data.Float's binary64 operation: the processor's, on the floats as the binary64 they are
            const int fi = float_ind();
            std::string xs;
            for (std::size_t i = 0; i < fn.params.size(); ++i) {
                o << "  const auto x" << i << " = mdf::float_double(to_" << fi << "(" << vname(fn.params[i]) << "));\n";
                o << "  if (!x" << i << ") orch::chr::fail(\"a float that is no binary64 value, given to " << op << "\");\n";
                xs += std::string(i ? ", " : "") + "*x" + std::to_string(i);
            }
            std::string v;
            if (op == "fadd64") v = "*x0 + *x1";
            else if (op == "fsub64") v = "*x0 - *x1";
            else if (op == "fmul64") v = "*x0 * *x1";
            else if (op == "fdiv64") v = "*x0 / *x1";
            else if (op == "fsqrt64") v = "std::sqrt(*x0)";
            else v = "std::fma(" + xs + ")";
            o << "  return from_" << fi << "(mdf::float_data(" << v << "));   // the processor's operation\n}\n";
            return;
        }
        if (!op.empty()) {
            // the prelude's operation on Peano numbers: one machine operation
            const std::string a = vname(fn.params[0]), b = fn.params.size() > 1 ? vname(fn.params[1]) : "";
            const std::string t = "W(" + std::to_string(true_index()) + ")", ff = "W(" + std::to_string(1 - true_index()) + ")";
            std::string v;
            if (op == "plus") v = "orch::chr::add(" + a + ", " + b + ")";
            else if (op == "mult") v = "orch::chr::mul(" + a + ", " + b + ")";
            else if (op == "minus") v = "orch::chr::monus(" + a + ", " + b + ")";
            else if (op == "max") v = "std::max(" + a + ", " + b + ")";
            else if (op == "leb") v = "(" + a + " <= " + b + " ? " + t + " : " + ff + ")";
            else if (op == "ltb") v = "(" + a + " < " + b + " ? " + t + " : " + ff + ")";
            else if (op == "beq_nat") v = "(" + a + " == " + b + " ? " + t + " : " + ff + ")";
            else if (op == "evenb") v = "(" + a + " % 2 == 0 ? " + t + " : " + ff + ")";
            o << "  return " << v << ";   // the machine's operation\n}\n";
            return;
        }
        if (p_.proposition && f == 0) {
            o << "  return " << coerce("W(1)", word(), res_[f]) << ";\n}\n";
            return;
        }
        stmts(out, f, fn.body, res_[f], 1, "");
        o << "  orch::chr::fail(\"no value\");\n}\n";
    }

    int float_ind() const {
        for (std::size_t i = 0; i < p_.inds.size(); ++i)
            if (short_of(p_.inds[i].name) == "float") return static_cast<int>(i);
        throw std::invalid_argument("a binary64 operation without Data.Float's float");
    }

    int true_index() const {
        for (const auto& I : p_.inds)
            if (I.enc == Ind::Enc::enumeration && short_of(I.name) == "bool")
                for (std::size_t c = 0; c < I.ctors.size(); ++c)
                    if (short_of(I.ctors[c].name) == "true") return static_cast<int>(c);
        return 1;
    }
};

}  // namespace

std::string native_op(const Fun& f) {
    // the prelude's (Coq.…) on Peano numbers, Data.Float's on binary64 (to nearest)
    static const std::map<std::string, std::size_t> ops = {{"plus", 2},   {"mult", 2},   {"minus", 2},   {"max", 2},    {"leb", 2},
                                                           {"ltb", 2},    {"beq_nat", 2}, {"evenb", 1},  {"fadd64", 2}, {"fsub64", 2},
                                                           {"fmul64", 2}, {"fdiv64", 2},  {"fsqrt64", 1}, {"ffma64", 3}};
    if (f.name.find('[') != std::string::npos) return "";
    std::string n = f.name;
    for (const char* m : {"Coq.", "Data.Float."})
        if (n.rfind(m, 0) == 0) n = n.substr(std::string(m).size());
    auto it = ops.find(n);
    return it != ops.end() && f.params.size() == it->second ? n : "";
}

bool native_float(const std::string& op) { return op.size() > 2 && op.compare(op.size() - 2, 2, "64") == 0; }

double native_float_op(const std::string& op, const std::vector<double>& a) {
    // (the processor's, in its default mode: to nearest, ties to even)
    if (op == "fadd64") return a[0] + a[1];
    if (op == "fsub64") return a[0] - a[1];
    if (op == "fmul64") return a[0] * a[1];
    if (op == "fdiv64") return a[0] / a[1];
    if (op == "fsqrt64") return std::sqrt(a[0]);
    if (op == "ffma64") return std::fma(a[0], a[1], a[2]);
    throw std::invalid_argument("no binary64 operation " + op);
}

std::string structured_cpp(const Program& p, const std::string& entry) { return Gen(p, entry).run(); }

}  // namespace spec::chr
