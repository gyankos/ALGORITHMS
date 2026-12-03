// formallogic -- Christine: the compiler (lib/christine/compiler.ex), the module loader and the
// REPL (lib/mix/tasks/christine.repl.ex).  The original ends by generating BEAM code; here a
// module ends with its environment, whose definitions spec::christine compiles to While.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <regex>
#include <set>
#include <sstream>
#include <thread>

#if defined(__unix__) || defined(__APPLE__)
#include <pthread.h>
#endif

#include "christine/christine.hpp"
#include "christine/semantics.hpp"

#ifndef CHRISTINE_DIR
#define CHRISTINE_DIR "christine"
#endif

namespace christine {

namespace fs = std::filesystem;

namespace {

std::string trim(const std::string& s) {
    const auto b = s.find_first_not_of(" \t\n\r");
    if (b == std::string::npos) return "";
    return s.substr(b, s.find_last_not_of(" \t\n\r") - b + 1);
}

void info(const Env& env, std::string& out, const std::string& msg) {
    if (env.verbose) out += msg + "\n";
}
void print(std::string& out, const std::string& msg) { out += msg + "\n"; }

void print_result(std::string& out, const T& type, const T& result, const std::string& crash = {}) {
    if (type) print(out, "TYPE: " + to_string(type));
    if (result) print(out, "EVAL: " + to_string(result));
    else if (!crash.empty()) print(out, "EVAL: {:error, {:eval_crash, \"" + crash + "\"}}");
}
void print_declaration(std::string& out, const std::string& name, const T& type, const T& term) {
    print(out, "⊢ Print: " + name);
    print_result(out, type, term);
}

T make_constr_term(int idx, const IndP& ind, const T& ty, std::vector<std::string> vars) {
    if (is(ty, Node::K::Pi)) {
        const std::string name = ty->name == "_" ? "a" + std::to_string(vars.size()) : ty->name;
        vars.push_back(name);
        return lam(name, ty->a, make_constr_term(idx, ind, ty->b, vars));
    }
    std::vector<T> args;
    for (const auto& v : vars) args.push_back(var(v));
    return constr(idx, ind, args);
}

using Loaded = std::set<std::string>;

struct Failure {
    std::string reason;
};

std::optional<std::string> find_module_path(const std::string& mod, const Paths& paths) {
    std::string file = mod;
    std::replace(file.begin(), file.end(), '.', '/');
    file += ".christine";
    for (const auto& d : paths.dirs)
        if (fs::exists(fs::path(d) / file)) return (fs::path(d) / file).string();
    const std::string short_name = mod.substr(mod.rfind('.') == std::string::npos ? 0 : mod.rfind('.') + 1) + ".christine";
    for (const auto& d : paths.dirs) {
        if (!fs::is_directory(d)) continue;
        std::vector<std::string> found;
        for (const auto& e : fs::recursive_directory_iterator(d))
            if (e.is_regular_file() && e.path().filename() == short_name) found.push_back(e.path().string());
        std::sort(found.begin(), found.end());
        if (!found.empty()) return found.front();
    }
    return std::nullopt;
}

std::string read_file(const std::string& p) {
    std::ifstream in(p, std::ios::binary);
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

Env collect_local_names(const Module& m, Env env, const std::string& prefix = "local") {
    for (const auto& d : m.decls) {
        if (d.k == Decl::K::Value) env.name_to_mod.put(d.name, prefix);
        else if (d.k == Decl::K::Data) {
            env.name_to_mod.put(d.name, prefix);
            for (const auto& c : d.constructors) env.name_to_mod.put(c.name, prefix);
        } else if (d.k == Decl::K::InductiveDecl && d.inductive) {
            env.name_to_mod.put(d.inductive->name, prefix);
            for (const auto& c : d.inductive->constrs) env.name_to_mod.put(c.name, prefix);
        }
    }
    return env;
}

/// populate_local_env: the error (tactic_error), or the environment
std::variant<Env, std::string> populate_local_env(const Module& m, Env acc, std::string& out, const std::optional<std::string>& prefix = std::nullopt) {
    auto full = [&](const std::string& n) { return prefix ? *prefix + "." + n : n; };
    for (const auto& d : m.decls) {
        switch (d.k) {
            case Decl::K::Value: {
                const std::string n_full = full(d.name);
                info(acc, out, "⚙ Defining " + n_full);
                if (d.tactics) {
                    auto s = solve_with_tactics(n_full, d.type, *d.tactics, acc, out);
                    if (!s.ok) return "{:tactic_error, \"" + n_full + "\", " + s.error + "}";
                    acc.global_ctx.put(n_full, d.type);
                    acc.defs.put(n_full, s.term);
                } else if (d.expr) {
                    const T ty = infer(acc, d.expr);
                    acc.defs.put(n_full, d.expr);
                    acc.global_ctx.put(n_full, ty);
                } else {
                    acc.ctx = acc.ctx.push(n_full, d.type);
                    acc.global_ctx.put(n_full, d.type);
                }
                acc.last_decl = n_full;
                break;
            }
            case Decl::K::InductiveDecl: {
                const std::string n_full = full(d.inductive->name);
                info(acc, out, "⚙ Defining Inductive " + n_full);
                auto named = std::make_shared<Inductive>(*d.inductive);
                named->name = n_full;
                const IndP ind = named;
                const T ind_ty = infer(acc, inductive(ind));
                acc.env.put(n_full, ind);
                for (const auto& c : ind->constrs) {
                    const T term = make_constr_term(c.index, ind, c.type, {});
                    acc.defs.put(ind->name + "." + c.name, term);
                    acc.defs.put(c.name, term);
                    acc.global_ctx.put(ind->name + "." + c.name, c.type);
                    acc.global_ctx.put(c.name, c.type);
                }
                acc.global_ctx.put(n_full, ind_ty);
                acc.last_decl = n_full;
                break;
            }
            case Decl::K::Command: {
                if (d.command == "check_kw") {
                    T ty;
                    std::string crash;
                    try {
                        ty = infer(acc, d.expr);
                    } catch (const Crash& e) {
                        crash = e.what();
                    }
                    print(out, "⊢ Check: " + to_string(d.expr));
                    if (ty) print_result(out, ty, nullptr);
                    else print(out, "TYPE: {:error, {:typechecker_crash, \"" + crash + "\"}}");
                } else if (d.command == "eval_kw") {
                    T ty, res;
                    std::string crash;
                    try {
                        ty = infer(acc, d.expr);
                    } catch (const Crash&) {
                        ty = nullptr;
                    }
                    try {
                        res = normalize(acc, d.expr);
                    } catch (const Crash& e) {
                        crash = e.what();
                    }
                    print(out, "⊢ Eval: " + to_string(d.expr));
                    print_result(out, ty, res, crash);
                } else if (d.command == "print_kw" && is(d.expr, Node::K::Var)) {
                    const std::string& name = d.expr->name;
                    std::optional<std::pair<std::string, T>> found;
                    for (const auto& [n, ty] : acc.global_ctx.map())
                        if (names_match(n, name)) {
                            found = std::make_pair(n, ty);
                            break;
                        }
                    if (!found)
                        if (const auto* c = acc.ctx.find_if([&](const std::string& n, const T&) { return names_match(n, name); }))
                            found = std::make_pair(c->name, c->type);
                    if (found) {
                        const T* term = acc.defs.get(found->first);
                        print_declaration(out, found->first, found->second, term ? *term : nullptr);
                    } else {
                        print(out, "Error: " + name + " is not defined");
                    }
                }
                break;
            }
            case Decl::K::Proof: {
                if (!acc.last_decl) break;
                const std::string n = *acc.last_decl;
                const auto* c = acc.ctx.find(n);
                if (!c) break;
                auto s = solve_with_tactics(n, c->type, d.proof, acc, out);
                if (!s.ok) return "{:tactic_error, \"" + n + "\", " + s.error + "}";
                acc.defs.put(n, s.term);
                break;
            }
            default: break;
        }
    }
    return acc;
}

std::variant<Env, std::string> load_module_to_env(const std::string& mod, const Env& env, const Loaded& loaded, const Paths& paths, std::string& out);

std::variant<Env, std::string> resolve_imports(const Module& m, const Env& env, const Loaded& loaded0, const Paths& paths, std::string& out) {
    if (loaded0.contains(m.name)) return env;
    Loaded loaded = loaded0;
    loaded.insert(m.name);
    Env acc = env;
    // the implicit prelude
    if (!(m.name == "Coq" || loaded.contains("Coq"))) {
        auto r = load_module_to_env("Coq", acc, loaded, paths, out);
        if (auto* e = std::get_if<Env>(&r)) {
            acc = *e;
            loaded.insert("Coq");
        } else if (std::get<std::string>(r) != ":module_not_found") {
            return std::get<std::string>(r);
        }
    }
    for (const auto& d : m.decls) {
        if (d.k != Decl::K::Import) continue;
        auto r = load_module_to_env(d.name, acc, loaded, paths, out);
        if (auto* e = std::get_if<std::string>(&r)) return "{:failed_to_import, \"" + d.name + "\", " + *e + "}";
        acc = std::get<Env>(r);
        loaded.insert(d.name);
    }
    return acc;
}

std::variant<Env, std::string> load_module_to_env(const std::string& mod, const Env& env, const Loaded& loaded, const Paths& paths, std::string& out) {
    if (loaded.contains(mod)) return env;
    auto path = find_module_path(mod, paths);
    if (!path) return std::string(":module_not_found");
    const std::string source = read_file(*path);
    Loaded inner = loaded;
    inner.insert(mod);
    try {
        auto lexed = lex(source);
        if (auto* e = std::get_if<std::string>(&lexed)) return "{:error, {:error, \"" + *e + "\"}}";
        auto p = parse_module(layout(std::get<std::vector<Token>>(lexed)));
        if (!p.ok) return "{:error, {:error, " + p.error + "}}";
        auto r = resolve_imports(p.module, env, inner, paths, out);
        if (auto* e = std::get_if<std::string>(&r)) return "{:error, {:error, " + *e + "}}";
        const Env with_locals = collect_local_names(p.module, std::get<Env>(r), mod);
        return populate_local_env(desugar(p.module, with_locals), with_locals, out, mod);
    } catch (const Crash& e) {
        return std::string("{:compiler_crash, ") + e.what() + "}";
    }
}

}  // namespace

Paths Paths::standard() {
    Paths p;
    if (const char* e = std::getenv("CHRISTINE_PATH")) {
        std::string s = e;
        std::size_t from = 0;
        while (true) {
            const auto c = s.find(':', from);
            const std::string d = s.substr(from, c == std::string::npos ? std::string::npos : c - from);
            if (!d.empty()) p.dirs.push_back(d);
            if (c == std::string::npos) break;
            from = c + 1;
        }
    }
    p.dirs.push_back(std::string(CHRISTINE_DIR) + "/lib");
    p.dirs.push_back(std::string(CHRISTINE_DIR) + "/test");
    return p;
}

std::optional<std::string> load_module(const std::string& name, Env& env, std::vector<std::string>& loaded, const Paths& paths, std::string& out) {
    const Loaded l(loaded.begin(), loaded.end());
    auto r = load_module_to_env(name, env, l, paths, out);
    if (auto* e = std::get_if<std::string>(&r)) return *e;
    env = std::get<Env>(r);
    if (std::find(loaded.begin(), loaded.end(), name) == loaded.end()) loaded.push_back(name);
    return std::nullopt;
}

Compiled compile_module(const std::string& source, std::string& out, const Paths& paths, bool verbose, std::chrono::milliseconds timeout) {
    Compiled c;
    auto lexed = lex(source);
    if (auto* e = std::get_if<std::string>(&lexed)) {
        c.error = "{:error, \"" + *e + "\"}";
        return c;
    }
    auto p = parse_module(layout(std::get<std::vector<Token>>(lexed)));
    if (!p.ok) {
        c.error = "{:error, " + p.error + "}";
        return c;
    }
    Env env;
    env.deadline = std::chrono::steady_clock::now() + timeout;
    env.verbose = verbose;
    auto r = resolve_imports(p.module, env, {}, paths, out);
    if (auto* e = std::get_if<std::string>(&r)) {
        c.error = *e;
        return c;
    }
    env = collect_local_names(p.module, std::get<Env>(r));
    const Module desugared = desugar(p.module, env);
    Env start = env;
    start.ctx = start.ctx.push("String", universe(0)).push("Number", universe(0));
    auto f = populate_local_env(desugared, start, out);
    if (auto* e = std::get_if<std::string>(&f)) {
        c.error = *e;
        return c;
    }
    c.env = std::get<Env>(f);
    if (auto err = check_module(desugared, c.env)) {
        c.error = "{:type_error, " + *err + "}";
        return c;
    }
    c.ok = true;
    c.module = desugared.name;
    c.desugared = desugared;
    return c;
}

// ================================================================ the REPL

Repl::Repl(const Paths& paths, bool load_all) : paths_(paths) {
    if (!load_all) return;
    // every module of the library and of the tests, in order
    for (const auto& d : paths_.dirs) {
        if (!fs::is_directory(d)) continue;
        std::vector<fs::path> files;
        for (const auto& e : fs::recursive_directory_iterator(d))
            if (e.is_regular_file() && e.path().extension() == ".christine") files.push_back(e.path());
        std::sort(files.begin(), files.end());
        for (const auto& f : files) {
            fs::path rel = fs::relative(f, d);
            rel.replace_extension();
            std::string mod;
            for (const auto& part : rel) mod += (mod.empty() ? "" : ".") + part.string();
            std::string printed;  // (what loading prints, as the original does)
            std::variant<Env, std::string> r;
            try {
                r = load_module_to_env(mod, env_, {}, paths_, printed);
            } catch (const Crash& e) {
                r = std::string(e.what());
            }
            loaded_ += printed;
            if (auto* e = std::get_if<Env>(&r)) {
                env_ = *e;
                loaded_ += "Loaded: " + mod + "\n";
            }
        }
    }
}

std::string Repl::banner() const {
    return "🧊 Christine Theorem Prover version 0.3.11 [Coq 6.3 Syntax]\n"
           "Copyright (c) 2016-2026 Groupoid Infinity\n"
           "https://groupoid.github.io/christine/\n\n" +
           loaded_;
}

std::string Repl::prompt() const { return proof_ ? "Proof> " : "Christine> "; }

bool Repl::line(const std::string& raw, std::string& out) {
    if (raw == ":q") return false;
    if (raw.empty()) return true;
    const std::string input = trim(raw);
    auto starts = [&](const char* p) { return input.rfind(p, 0) == 0; };
    try {
        if (starts("Theorem") || starts("Lemma") || starts("Corollary")) {
            auto lexed = lex(input);
            if (auto* e = std::get_if<std::string>(&lexed)) {
                print(out, "Error: {:error, \"" + *e + "\"}");
                proof_.reset();
                return true;
            }
            auto p = parse_declaration(layout(std::get<std::vector<Token>>(lexed)));
            if (!p.ok || p.decls.empty() || p.decls[0].k != Decl::K::Value) {
                print(out, "Error: " + (p.ok ? std::string("no theorem") : "{:error, " + p.error + "}"));
                proof_.reset();
                return true;
            }
            const std::string name = p.decls[0].name;
            print(out, "Proof started for " + name);
            const T target = desugar_expression(p.decls[0].type, env_);
            env_.global_ctx.put(name, target);
            proof_ = start_proof(name, target, env_);
            return true;
        }
        static const std::regex print_re(R"(^Print\s+\S+\.?$)");
        if (std::regex_match(input, print_re)) {
            std::string name = trim(input.substr(5));
            while (!name.empty() && name.back() == '.') name.pop_back();
            if (proof_ && proof_->name == name) {
                print_declaration(out, name, proof_->target, proof_->proof_term);
                return true;
            }
            if (const auto* c = env_.ctx.find(name)) {
                const T* d = env_.defs.get(name);
                print_declaration(out, name, c->type, d ? *d : nullptr);
                return true;
            }
            const std::string* mod = env_.name_to_mod.get(name);
            const std::string prefix = !mod || *mod == "local" ? "" : *mod + ".";
            const std::string full = name.find('.') != std::string::npos ? name : prefix + name;
            const T* ty = env_.global_ctx.get(full);
            if (!ty) ty = env_.global_ctx.get(name);
            if (ty) {
                const T* d = env_.defs.get(full);
                if (!d) d = env_.defs.get(name);
                print_declaration(out, full, *ty, d ? *d : nullptr);
                return true;
            }
            const IndP* i = env_.env.get(full);
            if (!i) i = env_.env.get(name);
            if (i) print(out, to_string(**i));
            else print(out, name + " is not defined");
            return true;
        }
        if (proof_) {
            if (input == "Qed.") {
                if (proof_->goals.empty()) {
                    print(out, "Proof complete!");
                    if (proof_->proof_term) {
                        env_.defs.put(proof_->name, proof_->proof_term);
                        env_.global_ctx.put(proof_->name, proof_->target);
                    }
                    proof_.reset();
                } else {
                    print(out, "Error: Proof not finished. Remaining goals: " + std::to_string(proof_->goals.size()));
                }
                return true;
            }
            auto r = apply_tactic(*proof_, input);
            if (!r.ok) {
                print(out, "Error: " + r.error);
                return true;
            }
            proof_ = r.ps;
            if (proof_->goals.empty()) print(out, "All goals solved!");
            else print(out, std::to_string(proof_->goals.size()) + " goals remaining.");
            return true;
        }
        // (an extension) :trace e -- the head reduction of e, step by step (christine/semantics.hpp)
        std::string expr_src = input;
        const bool tracing = starts(":trace ");
        if (tracing) expr_src = trim(input.substr(7));
        // an expression: its type and its normal form
        auto lexed = lex(expr_src);
        if (auto* e = std::get_if<std::string>(&lexed)) {
            print(out, "Error: {:error, \"" + *e + "\"}");
            return true;
        }
        auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
        if (!p.ok) {
            print(out, "Error: {:error, " + p.error + "}");
            return true;
        }
        const T d = desugar_expression(p.expr, env_);
        if (tracing) {
            HeadReduction h(env_);
            const auto tr = h.trace(d, 10000);
            print(out, "   " + to_string(d));
            for (const auto& [label, t] : tr) print(out, "⟶ " + label + "\n   " + to_string(t));
            print(out, "STEPS: " + std::to_string(tr.size()));
            return true;
        }
        const T type = infer(env_, d);
        const T result = normalize(env_, d);
        print_result(out, type, result);
    } catch (const Crash& e) {
        print(out, std::string("Error: ") + e.what());
    }
    return true;
}

void with_big_stack(const std::function<void()>& f, std::size_t bytes) {
    std::exception_ptr ep;
#if defined(__unix__) || defined(__APPLE__)
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, bytes);
    struct Arg {
        const std::function<void()>* f;
        std::exception_ptr* ep;
    } arg{&f, &ep};
    pthread_t th;
    auto run = [](void* p) -> void* {
        auto* a = static_cast<Arg*>(p);
        try {
            (*a->f)();
        } catch (...) {
            *a->ep = std::current_exception();
        }
        return nullptr;
    };
    if (pthread_create(&th, &attr, run, &arg) == 0) {
        pthread_join(th, nullptr);
    } else {
        f();
    }
    pthread_attr_destroy(&attr);
#else
    (void)bytes;
    f();
#endif
    if (ep) std::rethrow_exception(ep);
}

}  // namespace christine
