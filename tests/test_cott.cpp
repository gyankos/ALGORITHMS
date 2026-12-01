// Tests for the COtt engine (include/operational_semantics).
#include <iostream>
#include <string>

#include <operational_semantics.h>

namespace {

int failures = 0;
int checks = 0;

void check(bool ok, const char* what) {
    ++checks;
    if (!ok) {
        ++failures;
        std::cerr << "FAIL " << what << '\n';
    }
}

struct NoEq {};

/// A counter: n --inc--> n+1, or n --inc--> (n+1) mod period when period > 0.
struct Counter {
    long n = 0;
    bool operator==(const Counter&) const = default;
};

}  // namespace

template <> struct std::hash<Counter> {
    std::size_t operator()(const Counter& c) const noexcept { return std::hash<long>{}(c.n); }
};

namespace {

small_step_semantics<Counter, std::string> counter(long period) {
    small_step_semantics<Counter, std::string> s;
    s.add_rule([](const std::shared_ptr<Counter>& c) { return (bool)c; },
               [period](language_semantics<Counter, std::string, Counter>*, const std::shared_ptr<Counter>& c) {
                   const long next = period > 0 ? (c->n + 1) % period : c->n + 1;
                   return std::vector<std::pair<std::string, std::shared_ptr<Counter>>>{
                       {"inc", std::make_shared<Counter>(Counter{next})}};
               });
    return s;
}

}  // namespace

int main() {
    // EqualExists: same answers as before, without dereferencing a null pointer.
    check(CHECK::EqualExists<int>::value, "int has ==");
    check(CHECK::EqualExists<std::string>::value, "string has ==");
    check(!CHECK::EqualExists<NoEq>::value, "NoEq has no ==");
    check(CHECK::EqualExists<std::string, const char*>::value, "string == const char*");

    // visit(): unbounded on a finite system, bounded on an infinite one.
    auto finite = counter(3);
    check(finite.visit(std::make_shared<Counter>(Counter{0})), "finite cycle: complete");
    check(finite.visited_nodes.size() == 3, "finite cycle: 3 configurations");

    auto infinite = counter(0);
    check(!infinite.visit(std::make_shared<Counter>(Counter{0}), 10), "infinite: bound reached");
    check(infinite.visited_nodes.size() == 10, "infinite: 10 configurations visited");

    // Rules by priority: the first applicable rule wins.
    language_semantics<int, std::string, int> sem;
    sem.add_rule([](const std::shared_ptr<int>& x) { return *x > 0; },
                 [](auto*, const std::shared_ptr<int>&) {
                     return std::vector<std::pair<std::string, std::shared_ptr<int>>>{{"pos", std::make_shared<int>(1)}};
                 });
    sem.add_rule([](const std::shared_ptr<int>&) { return true; },
                 [](auto*, const std::shared_ptr<int>&) {
                     return std::vector<std::pair<std::string, std::shared_ptr<int>>>{{"any", std::make_shared<int>(0)}};
                 });
    check(sem(std::make_shared<int>(5)).front().first == "pos", "priority: first rule");
    check(sem(std::make_shared<int>(-5)).front().first == "any", "priority: fallback rule");

    std::cout << checks - failures << '/' << checks << " COtt checks passed\n";
    return failures == 0 ? 0 : 1;
}
