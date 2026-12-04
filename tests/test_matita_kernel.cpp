// formallogic -- the C++ kernel of Matita (include/matita/kernel.hpp) against Matita itself: every
// object of Matita 0.99.3's compiled library (tests/matita/library.sexp.gz, dumped from its .ng
// files by tools/matita/ng_dump.py) was accepted by Matita's kernel, and must be accepted here;
// and objects made ill-typed on purpose must be refused.
// usage: gzip -dc tests/matita/library.sexp.gz | test_matita_kernel
// GNU GPL v3 or later (see COPYING).
#include <chrono>
#include <iostream>
#include <string>

#include "matita/kernel.hpp"

using namespace matita;

namespace {
struct Mutant {
    const char* what;
    const char* error;  ///< a word of the refusal
    const char* obj;
};
// ill-typed objects, each refused for its own reason
const Mutant MUTANTS[] = {
        {"the recursive call is not on a smaller argument", "smaller", R"((Obj "cic:/test/plus_bad.con" 1 (Fixpoint true Regular (fn (t t) "plus_bad" 0 (Prod "_" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Prod "_" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))))) (Lambda "n" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Lambda "m" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Match (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0)) (Lambda "_" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0)))) (Rel 2) ((Rel 1) (Lambda "p" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Appl (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Con 0 2 0))) (Appl (Const (Ref "cic:/test/plus_bad.con" (Fix 0 0 1))) (Rel 3) (Rel 2)))))))))))))"},
        {"a false statement proved by refl", "not convertible", R"((Obj "cic:/test/false_eq.con" 2 (Constant (t) "false_eq" (Lambda "n" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Appl (Const (Ref "cic:/matita/basics/logic/eq.ind" (Con 0 1 2))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Rel 1))) (Prod "n" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Appl (Const (Ref "cic:/matita/basics/logic/eq.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Rel 1) (Appl (Const (Ref "cic:/matita/arithmetics/nat/plus.con" (Fix 0 0 1))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Con 0 1 0))) (Appl (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Con 0 2 0))) (Rel 1))))) Regular)))"},
        {"an argument of the wrong type", "wrong application", R"((Obj "cic:/test/wrong_arg.con" 1 (Constant () "wrong_arg" (Appl (Const (Ref "cic:/matita/basics/logic/eq.ind" (Con 0 1 2))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Sort Prop)) (Appl (Const (Ref "cic:/matita/basics/logic/eq.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Sort Prop) (Sort Prop)) Regular)))"},
        {"a non strictly positive inductive type", "ositive", R"((Obj "cic:/test/bad.ind" 0 (Inductive true 0 (ty () "bad" (Sort (Type (Type "cic:/matita/pts/Type0.univ"))) (con (t) "c" (Prod "_" (Prod "_" (Const (Ref "cic:/test/bad.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0)))) (Const (Ref "cic:/test/bad.ind" (Ind true 0 0)))))))))"},
        {"a constructor in a universe above its type", "not included", R"((Obj "cic:/test/big.ind" 0 (Inductive true 0 (ty () "big" (Sort (Type (Type "cic:/matita/pts/Type0.univ"))) (con (t) "mk" (Prod "_" (Sort (Type (Type "cic:/matita/pts/Type0.univ"))) (Const (Ref "cic:/test/big.ind" (Ind true 0 0)))))))))"},
        {"an informative elimination of a proposition", "elimination not allowed", R"((Obj "cic:/test/elim_bad.con" 1 (Constant (f) "elim_bad" (Lambda "p" (Appl (Const (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0)))) (Match (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2)) (Lambda "_" (Appl (Const (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0)))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Ind true 0 0)))) (Rel 1) ((Lambda "h" (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Con 0 1 0)))) (Lambda "h" (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Con 0 2 0))))))) (Prod "p" (Appl (Const (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0)))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Ind true 0 0)))) Regular)))"},
        {"a wrong height", "height", R"((Obj "cic:/test/height.con" 7 (Constant () "height" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Con 0 2 0))) (Prod "_" (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0)))) Regular)))"},
        {"a definition referring to itself", "Circular", R"((Obj "cic:/test/loop.con" 1 (Constant () "loop" (Const (Ref "cic:/test/loop.con" (Def 1))) (Const (Ref "cic:/matita/arithmetics/nat/nat.ind" (Ind true 0 0))) Regular)))"},
        {"a wrong relevance", "relevance", R"((Obj "cic:/test/rel.con" 1 (Constant (t) "rel" (Lambda "p" (Appl (Const (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0)))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Con 0 1 0)))) (Prod "p" (Appl (Const (Ref "cic:/matita/basics/logic/Or.ind" (Ind true 0 2))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0))) (Const (Ref "cic:/matita/basics/logic/True.ind" (Ind true 0 0)))) (Const (Ref "cic:/matita/basics/bool/bool.ind" (Ind true 0 0)))) Regular)))"}
};
}  // namespace

int main() {
    Environment env;  // (no universe declared: Type[n] declares Type[0] < … < Type[n] by itself)
    std::string line;
    std::size_t n = 0;
    while (std::getline(std::cin, line)) {
        if (line.empty() || line[0] == ';') continue;
        env.add(parse_obj(line));
        ++n;
    }
    const auto t0 = std::chrono::steady_clock::now();
    const auto failures = env.check_all();
    const double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    for (const auto& [u, why] : failures) std::cerr << "FAIL " << string_of_uri(u) << ": " << why.substr(0, 400) << "\n";
    std::cout << "matita kernel: " << n << " objects of Matita's library, " << env.checked() << " checked, " << failures.size()
              << " refused, in " << s << " s\n";
    int bad = failures.empty() && n > 0 ? 0 : 1;
    std::size_t refused = 0;
    for (const auto& m : MUTANTS) {
        const Obj o = parse_obj(m.obj);
        env.add(o);
        try {
            env.get_checked_obj(o.uri);
            std::cerr << "FAIL: accepted " << m.what << "\n";
            bad = 1;
        } catch (const std::exception& e) {
            if (std::string(e.what()).find(m.error) == std::string::npos) {
                std::cerr << "FAIL: " << m.what << " refused for another reason: " << e.what() << "\n";
                bad = 1;
            } else {
                ++refused;
            }
        }
    }
    std::cout << "matita kernel: " << refused << " of " << std::size(MUTANTS) << " ill-typed objects refused, each for its reason\n";
    // universes: Type[U] < Type[U] is inconsistent (basics/self_typing.ma needs `universe cyclic`)
    try {
        Environment e2;
        e2.add_lt_constraint(uri_of_string("cic:/test/U.univ"), uri_of_string("cic:/test/U.univ"));
        std::cerr << "FAIL: a cyclic universe constraint accepted\n";
        bad = 1;
    } catch (const TypeCheckerFailure&) {
    }
    return bad;
}
