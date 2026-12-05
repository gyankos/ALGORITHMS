// formallogic -- the Christine runtime of the services (spec/christine_rt.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/christine_rt.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <map>
#include <set>

#include "mdf/data.hpp"
#include "mdf/safe_math.hpp"

namespace spec::chr::rt {

namespace {

constexpr std::int64_t MAX = std::numeric_limits<std::int64_t>::max();

std::string short_name(const std::string& n) { return n.substr(n.rfind('.') == std::string::npos ? 0 : n.rfind('.') + 1); }

/// the compiled code: variables are slots of the activation
struct Code {
    enum class K { slot, word, ctor, call, match, let };
    K k = K::word;
    int slot = 0;
    bool last = false;  ///< slot: its last read (the match moves it)
    std::int64_t n = 0;
    int ind = -1, ctor = 0, fun = -1;
    Ind::Enc enc = Ind::Enc::general;
    std::vector<Code> kids;  ///< ctor, call: the arguments; match: the scrutinee; let: bound, body
    struct Case {
        std::vector<int> slots;
        std::vector<Code> body;  ///< (one)
    };
    std::vector<Case> cases;  ///< match: by constructor
};

enum class Native { none, plus, mult, minus, max, leb, ltb, beq, evenb, binary64 };

struct FunCode {
    int nparams = 0, nslots = 0;
    Code body;
    Native native = Native::none;
    std::string op;  ///< binary64: Data.Float's operation (fadd64, …)
    std::string name;
};

}  // namespace

struct Runtime::Impl {
    const Program& p;
    std::vector<FunCode> funs;
    std::int64_t true_index = 1;

    Impl(const Program& prog, bool natives) : p(prog) {
        for (std::size_t i = 0; i < p.inds.size(); ++i)
            if (short_name(p.inds[i].name) == "float") float_ind = static_cast<int>(i);
        for (const auto& I : p.inds)
            if (I.enc == Ind::Enc::enumeration && short_name(I.name) == "bool")
                for (std::size_t c = 0; c < I.ctors.size(); ++c)
                    if (short_name(I.ctors[c].name) == "true") true_index = static_cast<std::int64_t>(c);
        for (const auto& f : p.funs) {
            FunCode fc;
            fc.name = f.name;
            fc.nparams = static_cast<int>(f.params.size());
            std::map<std::string, int> scope;
            int next = 0;
            for (const auto& x : f.params) scope[x] = next++;
            fc.body = compile(f.body, scope, next);
            fc.nslots = next;
            live_before(fc.body, {});
            fc.native = natives ? native_of(f) : Native::none;
            if (fc.native == Native::binary64) fc.op = native_op(f);
            funs.push_back(std::move(fc));
        }
    }

    /// the slots read after c, given those read after it: each read of a slot that none reads
    /// after is its last -- the value is moved out of the slot (a matched node then has no other
    /// owner, and its fields are moved too)
    static std::set<int> live_before(Code& c, std::set<int> after) {
        switch (c.k) {
            case Code::K::slot:
                c.last = !after.count(c.slot);
                after.insert(c.slot);
                return after;
            case Code::K::word: return after;
            case Code::K::ctor:
            case Code::K::call:
                for (auto k = c.kids.rbegin(); k != c.kids.rend(); ++k) after = live_before(*k, std::move(after));
                return after;
            case Code::K::let: {
                std::set<int> l = live_before(c.kids[1], std::move(after));
                l.erase(c.slot);
                return live_before(c.kids[0], std::move(l));
            }
            case Code::K::match: {
                std::set<int> u;
                for (auto& cs : c.cases) {
                    if (cs.body.empty()) continue;
                    std::set<int> l = live_before(cs.body[0], after);
                    for (int x : cs.slots) l.erase(x);
                    u.insert(l.begin(), l.end());
                }
                return live_before(c.kids[0], std::move(u));
            }
        }
        return after;
    }

    static Native native_of(const Fun& f) {
        static const std::map<std::string, Native> ops = {{"plus", Native::plus}, {"mult", Native::mult},   {"minus", Native::minus},
                                                           {"max", Native::max},   {"leb", Native::leb},     {"ltb", Native::ltb},
                                                           {"beq_nat", Native::beq}, {"evenb", Native::evenb}};
        const std::string op = native_op(f);
        if (native_float(op)) return Native::binary64;
        auto it = ops.find(op);
        return it == ops.end() ? Native::none : it->second;
    }

    Code compile(const IExpr& e, std::map<std::string, int>& scope, int& next) {
        Code c;
        switch (e.k) {
            case IExpr::K::var: {
                auto it = scope.find(e.name);
                if (it == scope.end()) throw std::runtime_error("the program reads an unbound variable " + e.name);
                c.k = Code::K::slot;
                c.slot = it->second;
                return c;
            }
            case IExpr::K::num: {
                c.k = Code::K::word;
                const auto v = e.value.to_ll();
                if (!v || *v < 0) throw Overflow("the numeral " + e.value.to_string() + " is not a 64-bit natural");
                c.n = *v;
                return c;
            }
            case IExpr::K::unit:
                c.k = Code::K::word;
                c.n = 1;
                return c;
            case IExpr::K::ctor:
                c.k = Code::K::ctor;
                c.ind = e.ind;
                c.ctor = e.ctor;
                c.enc = p.inds[static_cast<std::size_t>(e.ind)].enc;
                for (const auto& a : e.args) c.kids.push_back(compile(a, scope, next));
                return c;
            case IExpr::K::call:
                c.k = Code::K::call;
                c.fun = e.fun;
                for (const auto& a : e.args) c.kids.push_back(compile(a, scope, next));
                return c;
            case IExpr::K::let: {
                c.k = Code::K::let;
                c.kids.push_back(compile(e.args[0], scope, next));
                c.slot = next++;
                auto inner = scope;
                inner[e.name] = c.slot;
                c.kids.push_back(compile(e.args[1], inner, next));
                return c;
            }
            case IExpr::K::match: {
                c.k = Code::K::match;
                c.ind = e.ind;
                c.enc = p.inds[static_cast<std::size_t>(e.ind)].enc;
                c.kids.push_back(compile(e.args[0], scope, next));
                const std::size_t nc = p.inds[static_cast<std::size_t>(e.ind)].ctors.size();
                c.cases.resize(nc);
                for (const auto& b : e.branches) {
                    if (b.ctor < 0 || static_cast<std::size_t>(b.ctor) >= nc) throw std::runtime_error("a case of no constructor");
                    auto inner = scope;
                    Code::Case cs;
                    for (const auto& v : b.vars) {
                        cs.slots.push_back(next);
                        inner[v] = next++;
                    }
                    cs.body.push_back(compile(b.body, inner, next));
                    c.cases[static_cast<std::size_t>(b.ctor)] = std::move(cs);
                }
                return c;
            }
        }
        return c;
    }

    // ---------------------------------------------------------------- the machine

    struct Item {
        enum class K { eval, build, call, match, let, ret };
        K k;
        const Code* c;
        std::size_t base = 0;  ///< ret: the caller's frame
    };

    static std::int64_t add(std::int64_t a, std::int64_t b) {
        std::int64_t r;
        if (__builtin_add_overflow(a, b, &r)) throw Overflow("a natural number past 2^63 - 1");
        return r;
    }

    int float_ind = -1;  ///< Data.Float's float, in the program

    /// a binary64 operation: the values as the binary64 they are, the processor's operation, the
    /// result as a float again
    Val binary64(const std::string& op, const Val* a, std::size_t n) const {
        std::vector<double> xs;
        for (std::size_t i = 0; i < n; ++i) {
            const auto d = mdf::float_double(to_number(a[i], float_ind));
            if (!d) throw std::runtime_error("a float that is no binary64 value, given to " + op);
            xs.push_back(*d);
        }
        return of_number(mdf::float_data(native_float_op(op, xs)), float_ind);
    }

    std::int64_t native(Native op, const Val* a) const {
        const std::int64_t x = a[0].n, y = op == Native::evenb ? 0 : a[1].n;
        const std::int64_t t = true_index, f = 1 - true_index;
        switch (op) {
            case Native::plus: return add(x, y);
            case Native::mult: {
                std::int64_t r;
                if (__builtin_mul_overflow(x, y, &r)) throw Overflow("a product past 2^63 - 1");
                return r;
            }
            case Native::minus: return x > y ? x - y : 0;
            case Native::max: return std::max(x, y);
            case Native::leb: return x <= y ? t : f;
            case Native::ltb: return x < y ? t : f;
            case Native::beq: return x == y ? t : f;
            case Native::evenb: return x % 2 == 0 ? t : f;
            case Native::none:
            case Native::binary64: break;
        }
        return 0;
    }

    Val run(std::vector<Val> args, Stats* st) const {
        if (funs.empty()) throw std::runtime_error("an empty program");
        Stats local;
        Stats& s = st ? *st : local;
        std::vector<Val> slots, vals;
        std::vector<Item> todo;
        std::size_t base = 0, depth = 0;
        auto enter = [&](int f, Val* a, std::size_t n) {
            const FunCode& fc = funs[static_cast<std::size_t>(f)];
            if (fc.native != Native::none) {
                ++s.natives;
                ++s.steps;
                if (fc.native == Native::binary64) return std::optional<Val>(binary64(fc.op, a, n));
                Val r;
                r.n = native(fc.native, a);
                return std::optional<Val>(r);
            }
            ++s.steps;
            if (++depth > s.max_depth) s.max_depth = depth;
            if (depth > 50'000'000) throw std::runtime_error("too deep a recursion");
            todo.push_back({Item::K::ret, nullptr, base});
            base = slots.size();
            slots.resize(base + static_cast<std::size_t>(fc.nslots));
            for (std::size_t i = 0; i < n; ++i) slots[base + i] = std::move(a[i]);
            todo.push_back({Item::K::eval, &fc.body});
            return std::optional<Val>();
        };
        if (args.size() < static_cast<std::size_t>(funs[0].nparams)) args.resize(static_cast<std::size_t>(funs[0].nparams));
        if (auto r = enter(0, args.data(), static_cast<std::size_t>(funs[0].nparams))) return *r;
        while (!todo.empty()) {
            const Item it = todo.back();
            todo.pop_back();
            const Code* c = it.c;
            switch (it.k) {
                case Item::K::eval:
                    switch (c->k) {
                        case Code::K::slot:
                            if (c->last) vals.push_back(std::move(slots[base + static_cast<std::size_t>(c->slot)]));
                            else vals.push_back(slots[base + static_cast<std::size_t>(c->slot)]);
                            break;
                        case Code::K::word: vals.push_back(Val{c->n, nullptr}); break;
                        case Code::K::ctor:
                        case Code::K::call:
                            todo.push_back({c->k == Code::K::ctor ? Item::K::build : Item::K::call, c});
                            for (auto k = c->kids.rbegin(); k != c->kids.rend(); ++k) todo.push_back({Item::K::eval, &*k});
                            break;
                        case Code::K::match:
                            todo.push_back({Item::K::match, c});
                            todo.push_back({Item::K::eval, &c->kids[0]});
                            break;
                        case Code::K::let:
                            todo.push_back({Item::K::let, c});
                            todo.push_back({Item::K::eval, &c->kids[0]});
                            break;
                    }
                    break;
                case Item::K::build: {
                    const std::size_t n = c->kids.size(), at = vals.size() - n;
                    Val v;
                    switch (c->enc) {
                        case Ind::Enc::peano: v.n = n == 0 ? 0 : add(vals[at].n, 1); break;
                        case Ind::Enc::enumeration: v.n = c->ctor; break;
                        case Ind::Enc::proposition: v.n = 1; break;
                        case Ind::Enc::general: {
                            auto node = std::make_shared<Node>();
                            node->ind = c->ind;
                            node->ctor = c->ctor;
                            node->fields.reserve(n);
                            for (std::size_t i = 0; i < n; ++i) node->fields.push_back(std::move(vals[at + i]));
                            v.p = std::move(node);
                            break;
                        }
                    }
                    vals.resize(at);
                    vals.push_back(std::move(v));
                    break;
                }
                case Item::K::call: {
                    const std::size_t n = c->kids.size(), at = vals.size() - n;
                    auto r = enter(c->fun, vals.data() + at, n);
                    vals.resize(at);
                    if (r) vals.push_back(std::move(*r));
                    break;
                }
                case Item::K::ret:
                    slots.resize(base);
                    base = it.base;
                    --depth;
                    break;
                case Item::K::let:
                    slots[base + static_cast<std::size_t>(c->slot)] = std::move(vals.back());
                    vals.pop_back();
                    todo.push_back({Item::K::eval, &c->kids[1]});
                    break;
                case Item::K::match: {
                    ++s.steps;
                    Val v = std::move(vals.back());
                    vals.pop_back();
                    int ctor = 0;
                    const Code::Case* cs = nullptr;
                    switch (c->enc) {
                        case Ind::Enc::peano:
                            ctor = v.n == 0 ? 0 : 1;
                            cs = &c->cases[static_cast<std::size_t>(ctor)];
                            if (ctor == 1 && !cs->slots.empty()) slots[base + static_cast<std::size_t>(cs->slots[0])] = Val{v.n - 1, nullptr};
                            break;
                        case Ind::Enc::enumeration:
                            if (v.n < 0 || static_cast<std::size_t>(v.n) >= c->cases.size()) throw std::runtime_error("no constructor of index " + std::to_string(v.n));
                            cs = &c->cases[static_cast<std::size_t>(v.n)];
                            break;
                        case Ind::Enc::proposition: throw std::runtime_error("a proof is not inspected");
                        case Ind::Enc::general: {
                            if (!v.p) throw std::runtime_error("a word where a value of " + p.inds[static_cast<std::size_t>(c->ind)].name + " is expected");
                            cs = &c->cases[static_cast<std::size_t>(v.p->ctor)];
                            const bool own = v.p.use_count() == 1;  // (no other owner: its fields are ours)
                            if (own) ++s.moved;
                            auto& fs = const_cast<Node&>(*v.p).fields;
                            for (std::size_t i = 0; i < cs->slots.size() && i < fs.size(); ++i)
                                slots[base + static_cast<std::size_t>(cs->slots[i])] = own ? std::move(fs[i]) : fs[i];
                            break;
                        }
                    }
                    if (cs->body.empty()) throw std::runtime_error("a match without the case of its constructor");
                    todo.push_back({Item::K::eval, &cs->body[0]});
                    break;
                }
            }
        }
        if (vals.size() != 1) throw std::runtime_error("the runtime's stack is not balanced");
        return vals[0];
    }

    // ---------------------------------------------------------------- the boundary

    int ind_of_tag(const std::string& type, const std::string& ctor, int* c) const {
        for (std::size_t i = 0; i < p.inds.size(); ++i) {
            const Ind& I = p.inds[i];
            if (short_name(I.name) != type && I.name != type) continue;
            for (std::size_t k = 0; k < I.ctors.size(); ++k)
                if (I.ctors[k].name == ctor || short_name(I.ctors[k].name) == ctor) {
                    *c = static_cast<int>(k);
                    return static_cast<int>(i);
                }
        }
        return -1;
    }

    static std::int64_t word_of(const mdf::Number& v) {
        // a natural number: floor(max(0, x))
        if (v.sign() <= 0) return 0;
        if (auto q = v.exact()) {
            const auto f = q->floor().to_ll();
            if (!f) throw Overflow("the argument " + v.to_string() + " is past 2^63 - 1");
            return *f;
        }
        const double d = std::floor(v.to_double());
        if (!(d < 9223372036854775808.0)) throw Overflow("the argument " + v.to_string() + " is past 2^63 - 1");
        return static_cast<std::int64_t>(d);
    }

    Val of_number(const mdf::Number& v, int ind) const {
        const mdf::Data* d = v.data();
        if (!d) {
            if (ind >= 0 && p.inds[static_cast<std::size_t>(ind)].enc == Ind::Enc::general)
                throw std::invalid_argument("a number " + v.to_string() + " where a value of " + p.inds[static_cast<std::size_t>(ind)].name + " is expected");
            Val w{word_of(v), nullptr};
            if (ind >= 0 && p.inds[static_cast<std::size_t>(ind)].enc == Ind::Enc::enumeration &&
                static_cast<std::size_t>(w.n) >= p.inds[static_cast<std::size_t>(ind)].ctors.size())
                throw std::invalid_argument(v.to_string() + " is no constructor of " + p.inds[static_cast<std::size_t>(ind)].name);
            return w;
        }
        const auto dot = d->tag.rfind('.');
        const std::string type = dot == std::string::npos ? std::string() : d->tag.substr(0, dot), ctor = d->tag.substr(dot == std::string::npos ? 0 : dot + 1);
        int c = 0;
        const int i = ind_of_tag(type, ctor, &c);
        if (i < 0) throw std::invalid_argument(d->tag + ": not a constructor of the Christine program's types");
        const Ind& I = p.inds[static_cast<std::size_t>(i)];
        const auto& C = I.ctors[static_cast<std::size_t>(c)];
        std::vector<Val> fields;
        std::size_t k = 0;
        for (std::size_t a = 0; a < C.args.size() && k < d->fields.size(); ++a) {
            if (C.args[a] == 'e') continue;
            const int f = C.args[a] == 'r' ? i : (a < C.fields.size() ? C.fields[a] : -1);
            fields.push_back(of_number(d->fields[k++], f));
        }
        switch (I.enc) {
            case Ind::Enc::peano: return Val{c == 0 ? 0 : add(fields.at(0).n, 1), nullptr};
            case Ind::Enc::enumeration: return Val{c, nullptr};
            case Ind::Enc::proposition: return Val{1, nullptr};
            case Ind::Enc::general: break;
        }
        auto node = std::make_shared<Node>();
        node->ind = i;
        node->ctor = c;
        node->fields = std::move(fields);
        return Val{0, std::move(node)};
    }

    mdf::Number to_number(const Val& v, int ind) const {
        if (!v.p) return mdf::Number(static_cast<long long>(v.n));
        const Ind& I = p.inds[static_cast<std::size_t>(v.p->ind)];
        const auto& C = I.ctors[static_cast<std::size_t>(v.p->ctor)];
        std::vector<mdf::Number> fields;
        std::size_t k = 0;
        for (std::size_t a = 0; a < C.args.size() && k < v.p->fields.size(); ++a) {
            if (C.args[a] == 'e') continue;
            const int f = C.args[a] == 'r' ? v.p->ind : (a < C.fields.size() ? C.fields[a] : -1);
            fields.push_back(to_number(v.p->fields[k++], f));
        }
        (void)ind;
        return mdf::make_data(short_name(I.name) + "." + short_name(C.name), fields);
    }
};

Runtime::Runtime(const Program& p, bool natives) : impl_(std::make_unique<Impl>(p, natives)) {}
Runtime::~Runtime() = default;
Val Runtime::run(std::vector<Val> args, Stats* stats) const { return impl_->run(std::move(args), stats); }
Val Runtime::of_number(const mdf::Number& v, int ind) const { return impl_->of_number(v, ind); }
mdf::Number Runtime::to_number(const Val& v, int ind) const { return impl_->to_number(v, ind); }
std::vector<std::string> Runtime::natives() const {
    std::vector<std::string> out;
    for (const auto& f : impl_->funs)
        if (f.native != Native::none) out.push_back(f.name);
    return out;
}

}  // namespace spec::chr::rt
