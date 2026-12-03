// formallogic -- cost expressions for the time certification of compiled
// architectures, in the spirit of CerCo (Amadio et al., "Certified complexity",
// the labelling approach): every construct of the source carries a cost label,
// the cost of a label is the number of steps the compiled target (the ambient
// process) takes for it, and the costs are lifted to the source as symbolic
// expressions in the inputs -- max over branches, loop bounds × body -- which
// the CerCo cost plug-in states as `ensures __cost <= __cost@pre + f(params)`.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace amb::cost {

struct Node;
using Cost = std::shared_ptr<const Node>;

struct Node {
    enum class Kind { num, var, add, sub, mul, max, ceil_div, floor_div, pos, inf, log2, exp2 };
    Kind kind = Kind::num;
    double value = 0;   ///< num; the divisor of ceil_div / floor_div
    std::string name;   ///< var
    std::vector<Cost> kids;
};

Cost num(double v);
Cost var(std::string name);
Cost infinite();  ///< no bound
Cost add(Cost a, Cost b);
Cost sub(Cost a, Cost b);
Cost mul(Cost a, Cost b);
Cost max(Cost a, Cost b);
Cost ceil_div(Cost a, double c);   ///< ⌈a / c⌉, c > 0
Cost floor_div(Cost a, double c);  ///< ⌊a / c⌋, c > 0
Cost pos(Cost a);                  ///< max(0, a)
Cost log2(Cost a);                 ///< ⌈log₂(max(0, a) + 1)⌉: the bit length of a (monotone)
Cost exp2(Cost a);                 ///< 2^max(0, a) (monotone): exponential recursions (subtract and conquer)

/// Replace variables by expressions.
Cost subst(const Cost& c, const std::map<std::string, Cost>& by);
std::set<std::string> vars(const Cost& c);
bool finite(const Cost& c);

std::string show(const Cost& c);
/// The value for given inputs (a missing variable: NaN).
double eval(const Cost& c, const std::map<std::string, double>& env);

struct Range {
    double lo, hi;
};
/// An interval containing every value, the variables ranging as given
/// (a missing variable: (-∞, +∞)).
Range bound(const Cost& c, const std::map<std::string, Range>& ranges);

/// "O(1)", "O(n)", "O(n·m)", "O(n²)", "O(n·log n)", or "unbounded": the degree in the variables.
std::string big_o(const Cost& c);
/// The same order, as a tight one: "Θ(…)" (for a bound certified tight)
std::string theta(const Cost& c);

}  // namespace amb::cost
