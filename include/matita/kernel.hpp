// formallogic -- the kernel of Matita (ng_kernel, Matita 0.99.3), in C++.
//
// The trusted core of the proof assistant: the type checker of the Calculus of (Co)Inductive
// Constructions as Asperti, Ricciotti, Sacerdoti Coen and Tassi describe it ("A compact kernel for
// the calculus of inductive constructions", Sadhana 34(1), 2009, Section 6), ported function by
// function from components/ng_kernel (nCic, nCicSubstitution, nCicReduction, nCicEnvironment,
// nCicTypeChecker).  Each judgement raises an error on an ill-typed term; nothing is ever "Any".
//
// Scope: the kernel checks objects of a library -- no metavariables, no implicit terms (the
// refiner's business, not the kernel's).  Terms use de Bruijn indices (Rel 1 the innermost
// binder), constants are references to objects by URI, universes are declared and ordered by
// constraints (`universe constraint Type[0] < Type[1]`, basics/pts.ma).
//
// Tested against Matita itself: every object of Matita's compiled standard library (the .ng files,
// read by tools/matita/ng_dump.py) checks here as it checked there (tests/test_matita_kernel.cpp).
// GNU GPL v3 or later (see COPYING); ported from Matita, GNU GPL v2 or later.
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace matita {

/// a URI, interned (two URIs are equal iff their ids are)
using Uri = int;
Uri uri_of_string(const std::string& s);
const std::string& string_of_uri(Uri u);

struct Ref {
    enum class K { Decl, Def, Fix, CoFix, Ind, Con };
    Uri uri = 0;
    K k = K::Decl;
    // Def: a = height; Fix: a = fixno, b = recparamno, c = height; CoFix: a = fixno;
    // Ind: inductive, a = tyno, b = leftno; Con: a = tyno, b = conno (from 1), c = leftno
    int a = 0, b = 0, c = 0;
    bool inductive = true;
    bool operator==(const Ref& o) const {
        return uri == o.uri && k == o.k && a == o.a && b == o.b && c == o.c && inductive == o.inductive;
    }
};
std::string to_string(const Ref& r);

/// a universe: Type0 when empty; a list of (Type u | Succ u | CProp u), their maximum
enum class Alg { Type, Succ, CProp };
using Universe = std::vector<std::pair<Alg, Uri>>;
struct Sort {
    bool prop = false;
    Universe u;
    bool operator==(const Sort& o) const { return prop == o.prop && u == o.u; }
};

struct Term;
using T = std::shared_ptr<const Term>;
struct Term {
    enum class K { Rel, Appl, Prod, Lambda, LetIn, Const, Sort, Implicit, Match };
    K k = K::Rel;
    int n = 0;                 ///< Rel
    std::string name;          ///< Prod, Lambda, LetIn: the binder
    T a, b, c;                 ///< Prod/Lambda (source, target); LetIn (type, term, body); Match (outtype, term)
    std::vector<T> args;       ///< Appl (head first, at least 2); Match: the patterns
    Ref ref;                   ///< Const, Match
    Sort sort;                 ///< Sort
};
T rel(int n);
T appl(std::vector<T> l);
T prod(std::string n, T s, T t);
T lambda(std::string n, T s, T t);
T letin(std::string n, T ty, T t, T bo);
T cnst(const Ref& r);
T sort(Sort s);
T match(const Ref& r, T outtype, T term, std::vector<T> pl);
bool equal(const T& a, const T& b);  ///< structural (OCaml's =)

// ---------------------------------------------------------------- objects

struct InductiveType {
    std::vector<bool> relevance;
    std::string name;
    T arity;
    struct Constructor {
        std::vector<bool> relevance;
        std::string name;
        T type;
    };
    std::vector<Constructor> constructors;
};
struct FixFun {
    std::vector<bool> relevance;
    std::string name;
    int recno = 0;
    T type, body;
};
struct Obj {
    enum class K { Constant, Fixpoint, Inductive };
    Uri uri = 0;
    int height = 0;
    K k = K::Constant;
    // Constant
    std::vector<bool> relevance;
    std::string name;
    T body;  ///< null for an axiom
    T type;
    // Fixpoint
    bool inductive = true;  ///< Fixpoint (false: CoFixpoint); Inductive (false: coinductive)
    bool projection = false;  ///< Fixpoint: the pragma `Projection (reduced when applied to a constructor)
    std::vector<FixFun> funs;
    // Inductive
    int leftno = 0;
    std::vector<InductiveType> types;
};

/// the errors of the kernel: an ill-typed object (TypeCheckerFailure), an object malformed in
/// a way the kernel does not expect (AssertFailure), and the environment's
struct TypeCheckerFailure : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct AssertFailure : std::runtime_error {
    using std::runtime_error::runtime_error;
};

// ---------------------------------------------------------------- the environment

/// The objects (by URI, unchecked), the universes and their constraints, and the cache of the
/// checked ones.  get_checked_obj checks an object (and, recursively, what it refers to) the first
/// time it is used, as NCicEnvironment does: a circular dependency, an unknown object, an object
/// depending on an ill-typed one are errors.
class Environment {
public:
    /// the objects the kernel may be asked about (not checked yet).  The universes are declared
    /// automatically, as Christine does: an object naming Type[n] (a URI …/TypeN.univ) declares
    /// Type[0] < Type[1] < … < Type[n], so the hierarchy needs no `universe constraint` lines
    /// (basics/pts.ma); a universe of another name still needs its constraints declared.
    void add(Obj o);
    bool has(Uri u) const { return objs_.count(u) != 0; }
    /// forget whether an object was checked (to check a new version of it)
    void forget(Uri u) {
        ok_.erase(u);
        bad_.erase(u);
    }
    /// declare a < b (Type universes, by URI); `acyclic` refuses an inconsistent one
    void add_lt_constraint(Uri a, Uri b, bool acyclic = true);
    /// Type[0] < Type[1] < … < Type[top], in the namespace of `prefix` (Matita: cic:/matita/pts/)
    void declare_levels(int top, const std::string& prefix = "cic:/matita/pts/");

    /// the object, checked (throws the reason it is not well typed)
    const Obj& get_checked_obj(Uri u);
    /// check every object added (in order); the failures, (uri, reason)
    std::vector<std::pair<Uri, std::string>> check_all();
    std::size_t checked() const noexcept { return ok_.size(); }

    // the universes (NCicEnvironment)
    bool universe_eq(const Universe& a, const Universe& b) const;
    bool universe_leq(const Universe& a, const Universe& b) const;
    bool universe_lt(const Universe& a, const Universe& b) const;
    bool are_sorts_convertible(bool test_eq_only, const Sort& s1, const Sort& s2) const;
    Sort typeof_sort(const Sort& s) const;
    static Universe max(const Universe& l1, const Universe& l2);

private:
    std::map<Uri, Obj> objs_;
    std::vector<Uri> order_;
    std::map<Uri, const Obj*> ok_;
    std::map<Uri, std::string> bad_;
    std::vector<Uri> frozen_;
    std::vector<std::pair<Uri, Uri>> lt_;
    std::vector<Uri> universes_;
    bool lt_path(Uri a, Uri b) const;
    bool lt_path_uri(std::vector<Uri> avoid, Uri a, Uri b) const;
    std::optional<Universe> sup(const Universe& l) const;
};

/// check one object in the environment (it is added if new); throws TypeCheckerFailure
void typecheck_obj(Environment& env, const Obj& o);

// ---------------------------------------------------------------- for an elaborator (untrusted users)

/// a local context, innermost first (Rel 1 is the first): declarations (body null) and definitions
struct Hyp {
    std::string name;
    T type, body;
};
using Context = std::vector<Hyp>;
/// the weak head normal form (delta: no definition of height > delta unfolded; 0: all)
T whd(Environment& env, const Context& ctx, const T& t);
/// the type of a well-typed term (throws TypeCheckerFailure on an ill-typed one)
T type_of(Environment& env, const Context& ctx, const T& t);
bool are_convertible(Environment& env, const Context& ctx, const T& a, const T& b);
/// the height an object must declare (1 + the highest of the constants it names; 0 for an
/// inductive type, an axiom, a cofixpoint), as the kernel computes it
int height_of(Environment& env, const Obj& o);
/// the relevance of a type's arguments: an argument is irrelevant when its type is a proposition
std::vector<bool> relevance_of_type(Environment& env, const Context& ctx, const T& ty);
T lift(int n, const T& t);
/// t with a substituted for Rel 1 (the others shifted down)
T subst1(const T& a, const T& t);

// ---------------------------------------------------------------- the S-expressions

/// tools/matita/ng_dump.py's syntax: one object per line, `(Obj "uri" height kind)`
Obj parse_obj(const std::string& text);
std::string to_string(const T& t);

}  // namespace matita
