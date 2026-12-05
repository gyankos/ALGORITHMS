#include "mdf/data.hpp"

#include <map>
#include <mutex>

namespace mdf::data {

namespace {

Safe bad(const std::string& why) { return Safe{Number(0), 0, why}; }

}  // namespace

std::shared_ptr<const Extern> construct(const std::string& tag, std::size_t arity) {
    auto x = std::make_shared<Extern>();
    x->name = tag.empty() ? "(tuple)" : tag;
    x->arity = arity;
    x->natural = false;
    x->builtin = Extern::Builtin::construct;
    x->tag = tag;
    x->apply = [tag](const std::vector<Number>& a) { return Safe{make_data(tag, a), 1, {}}; };
    return x;
}

std::shared_ptr<const Extern> project(std::size_t index) {
    auto x = std::make_shared<Extern>();
    x->name = "." + std::to_string(index);
    x->arity = 1;
    x->natural = false;
    x->builtin = Extern::Builtin::project;
    x->index = index;
    x->apply = [index](const std::vector<Number>& a) {
        const Data* d = a.at(0).data();
        if (!d) return bad("projection ." + std::to_string(index) + " of a number (" + a.at(0).to_string() + ")");
        if (index >= d->fields.size()) return bad("projection ." + std::to_string(index) + " of " + a.at(0).to_string() + ": no such field");
        return Safe{d->fields[index], 1, {}};
    };
    return x;
}

std::shared_ptr<const Extern> test(const std::string& tag) {
    auto x = std::make_shared<Extern>();
    x->name = "is " + tag;
    x->arity = 1;
    x->natural = true;
    x->builtin = Extern::Builtin::test;
    x->tag = tag;
    x->apply = [tag](const std::vector<Number>& a) {
        const Data* d = a.at(0).data();
        return Safe{Number(d && d->tag == tag ? 1 : 0), 1, {}};
    };
    return x;
}

std::shared_ptr<const Extern> trap() {
    auto x = std::make_shared<Extern>();
    x->name = "unreachable";
    x->arity = 0;
    x->natural = true;
    x->builtin = Extern::Builtin::trap;
    x->apply = [](const std::vector<Number>&) { return bad("unreachable code reached"); };
    return x;
}

std::shared_ptr<const Extern> checked() {
    auto x = std::make_shared<Extern>();
    x->name = "checked";
    x->arity = 1;
    x->natural = false;
    x->builtin = Extern::Builtin::checked;
    x->apply = [](const std::vector<Number>& a) { return Safe{a.at(0), 1, {}}; };  // (its kid evaluated by eval)
    return x;
}

std::shared_ptr<const Extern> defined() {
    auto x = std::make_shared<Extern>();
    x->name = "defined";
    x->arity = 1;
    x->natural = true;
    x->range = std::pair<Rational, Rational>{Rational(0), Rational(1)};
    x->builtin = Extern::Builtin::defined;
    x->apply = [](const std::vector<Number>&) { return Safe{Number(1), 1, {}}; };  // (its kid evaluated by eval)
    return x;
}

std::string show(const Extern& x, const std::vector<std::string>& args) {
    std::string as;
    for (const auto& a : args) as += (as.empty() ? "" : ", ") + a;
    switch (x.builtin) {
        case Extern::Builtin::construct:
            if (x.tag.empty()) return "(" + as + (args.size() == 1 ? "," : "") + ")";
            return args.empty() ? x.tag : x.tag + "(" + as + ")";
        case Extern::Builtin::project: return (args.empty() ? std::string("?") : args[0]) + "." + std::to_string(x.index);
        case Extern::Builtin::test: return (args.empty() ? std::string("?") : args[0]) + " is " + x.tag;
        case Extern::Builtin::trap: return "unreachable";
        case Extern::Builtin::checked: return "value of " + (args.empty() ? std::string("?") : args[0]);
        case Extern::Builtin::defined: return "defined " + (args.empty() ? std::string("?") : args[0]);
        default: return x.name + "(" + as + ")";
    }
}

}  // namespace mdf::data
