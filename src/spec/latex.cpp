// formallogic -- the compiled system (Multi-CCS with registers, finite-control ambients) in LaTeX,
// for KaTeX: spec::LatexView (spec/latex.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/latex.hpp"

#include <sstream>

namespace spec {

namespace {

/// text set in \mathtt: LaTeX's specials escaped, the operators as symbols
std::string tt(const std::string& s) {
    std::string out;
    for (std::size_t i = 0; i < s.size(); ++i) {
        const char c = s[i];
        const std::string two = s.substr(i, 2);
        if (two == "->") { out += "}\\to\\mathtt{"; ++i; continue; }
        if (two == "<=") { out += "}\\le\\mathtt{"; ++i; continue; }
        if (two == ">=") { out += "}\\ge\\mathtt{"; ++i; continue; }
        if (two == "!=") { out += "}\\ne\\mathtt{"; ++i; continue; }
        if (two == "==") { out += "}=\\mathtt{"; ++i; continue; }
        if (two == "&&") { out += "}\\land\\mathtt{"; ++i; continue; }
        if (two == "||") { out += "}\\lor\\mathtt{"; ++i; continue; }
        if (two == ":=") { out += "}\\mathrel{:=}\\mathtt{"; ++i; continue; }
        switch (c) {
            case '!': out += "}\\lnot\\mathtt{"; break;
            case '<': out += "}<\\mathtt{"; break;
            case '>': out += "}>\\mathtt{"; break;
            case '#': out += "\\#"; break;
            case '_': out += "\\_"; break;
            case '&': out += "\\&"; break;
            case '%': out += "\\%"; break;
            case '$': out += "\\$"; break;
            case '{': out += "\\{"; break;
            case '}': out += "\\}"; break;
            case '^': out += "\\hat{}"; break;
            case '~': out += "\\sim"; break;
            case '\\': out += "\\backslash"; break;
            case ' ': out += "\\ "; break;
            default: out += c;
        }
    }
    return "\\mathtt{" + out + "}";
}

/// a value for \htmlData: no comma, no equals sign, no brace
std::string data(const std::string& s) {
    std::string out;
    for (char c : s) out += (c == ',' || c == '=' || c == '{' || c == '}' || c == ' ') ? '_' : c;
    return out;
}

class Tex {
public:
    explicit Tex(const amb::RegisterTable& regs) : names_(regs.naming()) {}

    std::string proc(const amb::P& p, int prec = 0) const {
        using K = amb::Proc::Kind;
        switch (p->kind()) {
            case K::nil: return "\\mathbf{0}";
            case K::prefix: {
                std::string a = action(p->action());
                if (p->strong()) a = "\\lfloor " + a + "\\rfloor";
                const std::string s = a + ".\\," + proc(p->body(), 3);
                return prec > 3 ? "(" + s + ")" : s;
            }
            case K::amb: return "\\mathsf{" + plain(p->name()) + "}\\big[\\," + proc(p->body(), 0) + "\\,\\big]";
            case K::par: {
                std::string s;
                for (std::size_t i = 0; i < p->kids().size(); ++i) s += (i ? " \\;\\mid\\; " : "") + proc(p->kids()[i], 2);
                return prec > 1 ? "(" + s + ")" : s;
            }
            case K::sum: {
                std::string s;
                for (std::size_t i = 0; i < p->kids().size(); ++i) s += (i ? " \\;+\\; " : "") + proc(p->kids()[i], 3);
                return prec > 2 ? "(" + s + ")" : s;
            }
            case K::res: return "(\\nu\\, " + tt(p->name()) + ")\\," + proc(p->body(), 4);
            case K::constant: return ref(p->name());
        }
        return "?";
    }

    /// a reference to a definition: hoverable, clickable
    static std::string ref(const std::string& k) { return "\\htmlData{ref=" + data(k) + "}{\\mathit{" + plain(k) + "}}"; }

    /// a name as text in \mathit/\mathsf: specials escaped
    static std::string plain(const std::string& s) {
        std::string out;
        for (char c : s) {
            switch (c) {
                case '#': out += "\\#"; break;
                case '_': out += "\\_"; break;
                case '&': out += "\\&"; break;
                case '%': out += "\\%"; break;
                case '$': out += "\\$"; break;
                case '{': out += "\\{"; break;
                case '}': out += "\\}"; break;
                case ':': out += "{:}"; break;
                case ' ': out += "\\ "; break;
                default: out += c;
            }
        }
        return out;
    }

private:
    amb::Naming names_;

    std::string action(const amb::Action& a) const {
        using K = amb::Action::Kind;
        std::string s;
        switch (a.kind) {
            case K::tau: s = "\\tau"; break;
            case K::send: {
                std::string args;
                for (std::size_t i = 0; i < a.args.size(); ++i) args += (i ? ", " : "") + tt(amb::show(a.args[i], names_));
                s = "\\overline{" + tt(a.name) + "}" + (a.args.empty() ? "" : "\\langle " + args + "\\rangle");
                break;
            }
            case K::recv: {
                std::string ps;
                for (std::size_t i = 0; i < a.params.size(); ++i) ps += (i ? ", " : "") + tt(names_ ? names_(a.params[i]) : "x" + std::to_string(a.params[i]));
                s = tt(a.name) + (a.params.empty() ? "" : "(" + ps + ")");
                break;
            }
            case K::in: s = "\\mathsf{in}\\ " + tt(a.name); break;
            case K::out: s = "\\mathsf{out}\\ " + tt(a.name); break;
            case K::open: s = "\\mathsf{open}\\ " + tt(a.name); break;
            case K::effect: {
                const amb::Effect& e = *a.effect;
                using E = amb::Effect::Kind;
                switch (e.kind) {
                    case E::assign: s = "\\{" + tt((names_ ? names_(e.reg) : "x" + std::to_string(e.reg)) + ":=" + amb::show(*e.value, names_)) + "\\}"; break;
                    case E::guard: s = "[" + tt(amb::show(*e.cond, names_)) + "]"; break;
                    case E::input: s = tt(names_ ? names_(e.reg) : "x" + std::to_string(e.reg)) + "\\leftarrow ?"; break;
                    case E::event: s = "\\mathsf{ev}\\ " + tt(e.event); break;
                }
                break;
            }
        }
        // the statement it was compiled from
        if (a.line > 0) s = "\\htmlData{line=" + std::to_string(a.line) + ",fn=" + data(a.origin) + "}{" + s + "}";
        return s;
    }
};

}  // namespace

std::shared_ptr<const LatexView> latex_view(const amb::arch::Compiled& c) {
    auto v = std::make_shared<LatexView>();
    const Tex t(c.regs);
    v->system = t.proc(c.system);
    for (const auto& [k, p] : c.defs) {
        LatexView::Def d;
        d.name = k;
        // Srv:C, Client:x, Lock:L.v, Open:L, C.f (a function's body), C.f/… (its continuations)
        auto after = [&](const std::string& pre) { return k.rfind(pre, 0) == 0 ? k.substr(pre.size()) : std::string(); };
        if (!after("Srv:").empty()) {
            d.kind = "server";
            d.component = after("Srv:");
        } else if (!after("Client:").empty()) {
            d.kind = "client";
            d.component = after("Client:");
        } else if (!after("Lock:").empty()) {
            d.kind = "lock";
            d.component = after("Lock:").substr(0, after("Lock:").find('.'));
        } else if (!after("Open:").empty()) {
            d.kind = "opener";
            d.component = after("Open:");
        } else {
            const std::string fn = k.substr(0, k.find('/'));
            d.kind = k.find('/') == std::string::npos ? "function" : "continuation";
            d.function = fn;
            d.component = fn.substr(0, fn.find('.'));
        }
        d.tex = "\\htmlData{def=" + data(k) + "}{\\mathit{" + Tex::plain(k) + "}} \\triangleq " + t.proc(p);
        v->defs.push_back(std::move(d));
    }
    for (std::size_t x = 0; x < c.regs.size(); ++x) {
        const amb::Register& r = c.regs[x];
        v->registers.push_back(LatexView::Reg{r.name, r.owner, r.private_to, r.init ? r.init->to_string() : "", r.travels});
    }
    return v;
}

}  // namespace spec
