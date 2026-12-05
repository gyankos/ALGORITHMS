// formallogic -- Christine: a C++ port of the Christine theorem prover (groupoid/christine,
// version 0.3.11, Copyright (c) 2015-2026 Groupoid Infinity, DHARMA License), the whole
// language: the lexer, the layout, the parser of its Coq 6.3 syntax (Module, Inductive,
// Definition, Fixpoint, Theorem/Lemma ... Proof. ... Qed., Axiom, Check, Eval, Print, Import),
// the desugaring (match into eliminators, recursive calls into induction hypotheses), the
// type checker of its calculus of inductive constructions (infer, check, reduce, normalize,
// equal), the tactics (intro(s), simpl, exact, apply ... with, reflexivity, split, left, right,
// induction/destruct ... as, exists, rewrite [<-] ... with, discriminate, inversion, assert,
// assumption, and sequences t1; t2; the original's ring and intuition, which built no proof term
// and are not Matita's, are removed), the module loader and the REPL.
//
// The port follows the original function by function (lib/christine/*.ex): the same
// leniency (an ill-typed term infers an error value, which is printed as such), the same
// normal forms and the same printed results -- tests/test_christine.cpp compares its output
// on the original's test files with the original's.  Where the original iterates an Elixir
// map, the port iterates its keys in order (as Elixir does for maps of up to 32 keys).
// The original compiles to BEAM; here a Christine function is compiled to While instead
// (spec::christine_bridge, for the orchestration language).
// GNU GPL v3 or later (see COPYING) for the port; the original under the DHARMA License.
#pragma once

#include <atomic>
#include <chrono>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace christine {

// ================================================================ terms (AST)

struct Node;
using T = std::shared_ptr<const Node>;
struct Inductive;
using IndP = std::shared_ptr<const Inductive>;

struct Constructor {
    int index = 0;
    std::string name;
    T type;
    std::vector<std::string> arg_names;  ///< its arguments' names as written ((x : A) …: a record's fields), "" if none
};
struct Inductive {
    std::string name;
    std::vector<std::pair<std::string, T>> params;
    bool params_nil = false;  ///< (Elixir nil: an inductive known by name only)
    int level = 0;
    std::vector<Constructor> constrs;
    bool constrs_nil = false;
    T arity;            ///< as declared (indices -> sort; null: none written)
};

/// The terms of the core (Var … String), of the surface language (Lambda, Case,
/// BinderConstructor), and the errors an ill-typed term infers.
struct Node {
    enum class K { Var, Universe, Pi, Lam, App, Inductive, Constr, Ind, Fixpoint, Let, Number, String, Lambda, Case, BinderCons, Error };
    K k = K::Var;
    std::string name;                 ///< Var, Pi/Lam binder, Fixpoint, BinderCons, Error tag
    long long value = 0;              ///< Universe level, Number
    T a, b;                           ///< Pi(domain, codomain) Lam(domain, body) App(func, arg) Ind(motive, term) Fixpoint(domain, body) Let(-, body) Lambda(-, body) Case(expr, -) Error(payload, -)
    IndP ind;                         ///< Inductive, Constr, Ind
    int index = 0;                    ///< Constr
    std::vector<T> args;              ///< Constr args, Ind cases, Fixpoint args, BinderCons args
    std::optional<std::string> fix_name;  ///< Ind: originating fixpoint
    std::vector<T> fix_args;
    bool has_fix_args = false;
    std::vector<std::pair<std::string, T>> decls;  ///< Let decls, Lambda binders (name, type)
    std::vector<std::pair<T, T>> branches;         ///< Case
    std::string str;                  ///< String value; Error: the printed form
    /// the names occurring in the term (variables and binders), as a 64-bit Bloom filter: a
    /// substitution of x skips a subterm whose filter lacks x's bit.  Computed once, when first
    /// asked (0: not yet; a computed one has bit 0 set)
    mutable std::atomic<std::uint64_t> names{0};
    Node() = default;
    Node(const Node& o)
        : k(o.k), name(o.name), value(o.value), a(o.a), b(o.b), ind(o.ind), index(o.index), args(o.args), fix_name(o.fix_name),
          fix_args(o.fix_args), has_fix_args(o.has_fix_args), decls(o.decls), branches(o.branches), str(o.str) {}
    Node& operator=(const Node& o) {
        k = o.k; name = o.name; value = o.value; a = o.a; b = o.b; ind = o.ind; index = o.index; args = o.args;
        fix_name = o.fix_name; fix_args = o.fix_args; has_fix_args = o.has_fix_args; decls = o.decls; branches = o.branches; str = o.str;
        names.store(0, std::memory_order_relaxed);
        return *this;
    }
};
/// a name's bit in Node::names
std::uint64_t name_bit(const std::string& n);
/// the term's Node::names (computed and kept on first use)
std::uint64_t names_of(const T& t);

// constructors
T var(const std::string& n);
T universe(long long level);
T pi(const std::string& x, T a, T b);
T arrow(T a, T b);
T lam(const std::string& x, T a, T b);
T app(T f, T a);
T inductive(IndP i);
T constr(int index, IndP ind, std::vector<T> args);
T ind_elim(IndP ind, T motive, std::vector<T> cases, T term, std::optional<std::string> fix_name = std::nullopt,
           std::vector<T> fix_args = {}, bool has_fix_args = false);
T fixpoint(const std::string& name, T domain, T body, std::vector<T> args = {});
T let(std::vector<std::pair<std::string, T>> decls, T body);
T number(long long v);
T string_lit(const std::string& s);
T lambda(std::vector<std::pair<std::string, T>> binders, T body);
T case_(T expr, std::vector<std::pair<T, T>> branches);
T binder_cons(const std::string& name, std::vector<T> args);
/// {:error, …}: tag (unbound_variable, application_requires_pi, …), payload, its printed form
T error(const std::string& tag, T payload, const std::string& printed);

bool is(const T& t, Node::K k);
bool is_var(const T& t, const std::string& name);
/// Elixir's ==: the same structure everywhere
bool deep_equal(const T& x, const T& y);
bool deep_equal(const IndP& x, const IndP& y);
/// A total order on terms
int compare(const T& x, const T& y);

/// AST.to_string
std::string to_string(const T& t);
std::string to_string(const Inductive& i);
/// AST.names_match?: equal, or one a qualified form of the other (case-insensitive)
bool names_match(const std::string& a, const std::string& b);

// ================================================================ surface declarations

struct Decl {
    enum class K { Value, TypeSig, Data, InductiveDecl, Command, Proof, Import, Skipped, ModuleStart, SectionStart };
    K k = K::Skipped;
    std::string name;
    std::vector<std::pair<std::string, T>> binders;   ///< Value; Data params
    T expr, type;                                     ///< Value; TypeSig (type); Command (expr)
    bool is_fixpoint = false;
    std::optional<std::vector<std::string>> tactics;  ///< Value (tactics: always nil from the parser)
    struct DataConstructor {
        std::string name;
        std::vector<std::pair<std::string, T>> params;
        T type;
    };
    std::vector<DataConstructor> constructors;        ///< Data
    IndP inductive;                                   ///< InductiveDecl (after desugaring)
    std::string command;                              ///< Command: check_kw, eval_kw, search_kw, print_kw
    std::vector<std::string> proof;                   ///< Proof: the tactics, as text
};
struct Module {
    std::string name;
    std::vector<Decl> decls;
};

// ================================================================ the environment

template <class V>
class PMap {  // a map shared until written (copy on write)
public:
    PMap() : m_(std::make_shared<std::map<std::string, V>>()) {}
    const V* get(const std::string& k) const {
        auto it = m_->find(k);
        return it == m_->end() ? nullptr : &it->second;
    }
    void put(const std::string& k, V v) {
        if (m_.use_count() > 1) m_ = std::make_shared<std::map<std::string, V>>(*m_);
        (*m_)[k] = std::move(v);
    }
    const std::map<std::string, V>& map() const { return *m_; }
    /// the map's identity, kept alive by the holder (the reducer's sharing: spec below)
    std::shared_ptr<const void> identity() const { return m_; }

private:
    std::shared_ptr<std::map<std::string, V>> m_;
};

/// A persistent list of (name, type): ctx
class Ctx {
public:
    struct Cell {
        std::string name;
        T type;
        std::shared_ptr<const Cell> next;
    };
    Ctx() = default;
    Ctx push(const std::string& n, T t) const {
        Ctx c;
        c.head_ = std::make_shared<const Cell>(Cell{n, std::move(t), head_});
        c.size_ = size_ + 1;
        return c;
    }
    /// List.keyfind
    const Cell* find(const std::string& n) const {
        for (const Cell* c = head_.get(); c; c = c->next.get())
            if (c->name == n) return c;
        return nullptr;
    }
    template <class F>
    const Cell* find_if(F f) const {
        for (const Cell* c = head_.get(); c; c = c->next.get())
            if (f(c->name, c->type)) return c;
        return nullptr;
    }
    std::vector<std::pair<std::string, T>> items() const {  ///< head first
        std::vector<std::pair<std::string, T>> out;
        for (const Cell* c = head_.get(); c; c = c->next.get()) out.emplace_back(c->name, c->type);
        return out;
    }
    static Ctx from(const std::vector<std::pair<std::string, T>>& items) {  ///< items head first
        Ctx c;
        for (auto it = items.rbegin(); it != items.rend(); ++it) c = c.push(it->first, it->second);
        return c;
    }
    std::size_t size() const { return size_; }
    bool empty() const { return !head_; }
    std::shared_ptr<const void> identity() const { return head_; }

private:
    std::shared_ptr<const Cell> head_;
    std::size_t size_ = 0;
};

struct Env {
    PMap<IndP> env;                  ///< name -> inductive
    Ctx ctx;                         ///< (name, type), innermost first
    PMap<T> defs;                    ///< name -> term
    PMap<T> global_ctx;              ///< name -> type
    PMap<std::string> name_to_mod;   ///< name -> module ("local")
    PMap<bool> untyped;              ///< the definitions written with no type (their type inferred)
    std::optional<std::chrono::steady_clock::time_point> deadline;
    bool verbose = false;
    std::optional<std::string> last_decl;
    Env with_ctx(const std::string& n, T t) const {
        Env e = *this;
        e.ctx = ctx.push(n, std::move(t));
        return e;
    }
};

/// The errors the original raises (rescued by the compiler, the REPL)
struct Crash : std::runtime_error {
    using std::runtime_error::runtime_error;
};

// ================================================================ the pipeline

struct Token {
    std::string kind;  ///< the original's atoms: ident, number, string, operator, dot, colon, assign, …
    int line = 0, col = 0;
    std::string text;  ///< ident, operator, string
    long long number = 0;
};
/// Lexer.lex: tokens, or the error message
std::variant<std::vector<Token>, std::string> lex(const std::string& source);
/// Layout.resolve: the virtual braces and semicolons
std::vector<Token> layout(const std::vector<Token>& tokens);

/// Parser results: ok, or an error (the reason, printed)
struct ParseResult {
    bool ok = false;
    std::string error;
    Module module;
    T expr;
    std::vector<Decl> decls;
    std::size_t rest = 0;  ///< index of the first token not consumed
};
ParseResult parse_module(const std::vector<Token>& tokens);
ParseResult parse_expression(const std::vector<Token>& tokens);
ParseResult parse_declaration(const std::vector<Token>& tokens);

/// The desugaring of recursive definitions.  The original (lib/christine/desugar.ex) turns a
/// recursive call f … k … into the induction hypothesis ih_k, which the eliminator computes with
/// the other arguments of the outer call: a recursive call with other arguments (minus k j,
/// beq_nat k j) is computed wrongly (beq_nat 3 3 = false, minus 5 2 = 5); it takes, for each
/// constructor, the first branch naming it (Succ Zero hides Succ (Succ k)), and has no variable
/// or wildcard patterns.  By default the port desugars as Coq does: a recursive definition is a
/// fixpoint whose recursive calls stay calls (unfolded when the decreasing argument is a
/// constructor), nested, numeric, variable and wildcard patterns are compiled into nested
/// eliminators, row by row.  `original_desugaring` reproduces the original, bugs included
/// (the golden tests compare the original's output in that mode).
struct Options {
    bool original_desugaring = false;
    bool evaluator = true;  ///< closed terms normalised by the environment machine (else: by the reducer only)
    /// with the corrected desugaring: each module's declarations checked by Matita's kernel
    /// (christine/kernel_check.hpp); one it refuses fails the module
    bool kernel = true;
};
Options& options();

Module desugar(const Module& m, const Env& env);
Decl desugar_decl(const Decl& d, const Env& env);
T desugar_expression(const T& e, const Env& env, const std::optional<std::string>& func_name = std::nullopt);

// the type checker
T infer(const Env& e, const T& t);
T check(const Env& e, const T& t, const T& ty);  ///< nullptr: ok; else the error
bool equal(const Env& e, const T& a, const T& b);
bool structural_equal(const Env& e, const T& a, const T& b);
T normalize(const Env& e, const T& t);
T reduce(const Env& e, const T& t, long fuel = 500000);
T subst(const std::string& x, const T& v, const T& t);
/// a definition's type as written: not Any, nor a product ending in Any (the desugaring's
/// "no type written", with the parameters' types)
bool written_type(const T& type);
T subst_simultaneous(const std::map<std::string, T>& bindings, const T& t);
T unfold_number(long long n);
std::optional<std::pair<T, T>> unwrap_eq(const T& term);
std::pair<T, std::vector<T>> collect_app_args(const T& t);
std::optional<std::string> check_module(const Module& m, const Env& env);  ///< the type error, if any

// the tactics
struct ProofState {
    std::string name;
    T target;
    Env env;
    std::vector<std::pair<Ctx, T>> goals;
    T proof_term;
    std::function<T(std::vector<T>)> reconstructor;
};
ProofState start_proof(const std::string& name, const T& target, const Env& env);
struct TacticResult {
    bool ok = false;
    ProofState ps;
    std::string error;  ///< the reason, printed
};
TacticResult apply_tactic(const ProofState& ps, const std::string& tactic);
TacticResult apply_to_all_goals(const ProofState& ps, const std::string& tactic);
/// solve_with_tactics: the proof term, or the error (and what the original prints)
struct Solved {
    bool ok = false;
    T term;
    std::string error;
};
Solved solve_with_tactics(const std::string& name, const T& target, const std::vector<std::string>& tactics, const Env& env,
                          std::string& out);

// ================================================================ modules, sessions

/// Where modules are found: Mod.Sub -> <dir>/Mod/Sub.christine (then any …/Sub.christine)
struct Paths {
    std::vector<std::string> dirs;  ///< default: the library shipped (christine/lib) and the tests
    static Paths standard();
};

/// Compiler.compile_module: the result, and what it printed
struct Compiled {
    bool ok = false;
    std::string module;
    std::string error;
    Env env;            ///< the environment of the module, its declarations defined
    Module desugared;
    std::size_t kernel_checked = 0;                                   ///< declarations the kernel accepted
    std::vector<std::pair<std::string, std::string>> kernel_unchecked;  ///< (name, why): not translated
};
Compiled compile_module(const std::string& source, std::string& out, const Paths& paths = Paths::standard(),
                        bool verbose = false, std::chrono::milliseconds timeout = std::chrono::milliseconds(10000));
/// Compiler.load_module_to_env
std::optional<std::string> load_module(const std::string& name, Env& env, std::vector<std::string>& loaded, const Paths& paths,
                                       std::string& out);

/// The REPL (mix christine.repl): one line in, the lines printed out
class Repl {
public:
    explicit Repl(const Paths& paths = Paths::standard(), bool load_all = true);
    std::string banner() const;
    std::string prompt() const;
    /// false at :q
    bool line(const std::string& input, std::string& out);
    const Env& env() const { return env_; }

private:
    Paths paths_;
    Env env_;
    std::optional<ProofState> proof_;
    std::string loaded_;
};

// ================================================================ the proof assistant (à la Matita)

/// A sentence of a script: a declaration, a theorem's statement, a tactic, Proof., Qed. -- the text
/// up to a dot followed by a blank or the end (not a qualified name's, not in a comment or string)
struct Sentence {
    enum class K { module, import, decl, theorem, proof, tactic, qed, admitted, end };
    K k = K::decl;
    std::size_t begin = 0, end = 0;  ///< byte offsets in the script: [begin, end), the dot included
    std::string text;                ///< without the final dot
};
std::vector<Sentence> sentences(const std::string& script);

struct GoalView {
    std::vector<std::pair<std::string, std::string>> hyps;  ///< oldest first: (name, type)
    std::string conclusion;
};
/// The nCic browser: what the environment holds, as the script defined it (and the imports)
struct BrowserEntry {
    std::string name;
    std::string kind;    ///< inductive, constructor, eliminator, definition, fixpoint, theorem, axiom
    std::string type, body;
    std::string status;  ///< defined, proved (a closed goal), open (being proved), admitted, failed
    std::string module;  ///< "" for the script's own, else the module imported
    std::size_t sentence = 0;  ///< the script's: where it is declared
    std::string program;       ///< a proved theorem's proof as a While program (while_of_proof)
};
/// The script executed up to a sentence: the locked region, the goals, the environment
struct ScriptState {
    std::vector<Sentence> sentences;
    std::size_t executed = 0;              ///< the sentences executed: [0, executed)
    std::vector<std::string> output;       ///< per executed sentence: what it printed
    std::optional<std::size_t> error_at;   ///< the sentence that failed (not executed)
    std::string error;
    std::string proving;                   ///< the theorem being proved ("" outside a proof)
    std::vector<GoalView> goals;           ///< its open goals (the first is the current one)
    std::string program;                   ///< the proof so far, as a While program: its open goals are …
    std::vector<BrowserEntry> browser;     ///< the script's declarations, in order
    std::vector<BrowserEntry> imported;    ///< the imports' (the prelude's included)
};
/// Curry-Howard: a proof term of `type` as a While program -- its ∀ the parameters, an induction on
/// a Peano number the loop of its primitive recursion (the hypothesis the accumulator), any other
/// elimination a match (the hypotheses recursive calls); an open goal (a variable ?k) is …
std::string while_of_proof(const std::string& name, const T& type, const T& term);
/// a term as the prover shows it: the inductives by their names, unqualified (Coq.nat.Succ: Succ)
std::string pretty(const T& t);
/// Executes the script's sentences [0, upto): stops at the first that fails (its error, the state
/// before it).  Every call starts afresh (the imports cached).
ScriptState execute(const std::string& script, std::size_t upto, const Paths& paths = Paths::standard());

/// Run `f` on a thread with a large stack (the original's recursion is deep)
void with_big_stack(const std::function<void()>& f, std::size_t bytes = std::size_t(1) << 30);

}  // namespace christine
