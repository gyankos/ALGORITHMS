// formallogic -- a small JSON value, for the IDE's exports (spec/ide.hpp).
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cmath>
#include <cstdio>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace spec::json {

class Value;
using Array = std::vector<Value>;
/// An object keeps its keys in the order they are set.
using Object = std::vector<std::pair<std::string, Value>>;

class Value {
public:
    Value() : v_(nullptr) {}
    Value(std::nullptr_t) : v_(nullptr) {}
    Value(bool b) : v_(b) {}
    Value(int i) : v_(static_cast<double>(i)) {}
    Value(long i) : v_(static_cast<double>(i)) {}
    Value(long long i) : v_(static_cast<double>(i)) {}
    Value(unsigned i) : v_(static_cast<double>(i)) {}
    Value(unsigned long i) : v_(static_cast<double>(i)) {}
    Value(unsigned long long i) : v_(static_cast<double>(i)) {}
    Value(double d) : v_(d) {}
    Value(const char* s) : v_(std::string(s)) {}
    Value(std::string s) : v_(std::move(s)) {}
    Value(Array a) : v_(std::make_shared<Array>(std::move(a))) {}
    Value(Object o) : v_(std::make_shared<Object>(std::move(o))) {}

    static Value array() { return Value(Array{}); }
    static Value object() { return Value(Object{}); }

    /// obj[key] = value (an object), arr.push(value) (an array)
    Value& set(const std::string& k, Value x) {
        auto& o = *std::get<std::shared_ptr<Object>>(v_);
        for (auto& [kk, vv] : o)
            if (kk == k) {
                vv = std::move(x);
                return *this;
            }
        o.emplace_back(k, std::move(x));
        return *this;
    }
    Value& push(Value x) {
        std::get<std::shared_ptr<Array>>(v_)->push_back(std::move(x));
        return *this;
    }
    std::size_t size() const {
        if (auto a = std::get_if<std::shared_ptr<Array>>(&v_)) return (*a)->size();
        if (auto o = std::get_if<std::shared_ptr<Object>>(&v_)) return (*o)->size();
        return 0;
    }

    std::string dump() const {
        std::string out;
        write(out);
        return out;
    }

private:
    std::variant<std::nullptr_t, bool, double, std::string, std::shared_ptr<Array>, std::shared_ptr<Object>> v_;

    static void quote(std::string& out, const std::string& s) {
        out += '"';
        for (unsigned char c : s) {
            switch (c) {
                case '"': out += "\\\""; break;
                case '\\': out += "\\\\"; break;
                case '\n': out += "\\n"; break;
                case '\r': out += "\\r"; break;
                case '\t': out += "\\t"; break;
                default:
                    if (c < 0x20) {
                        char b[8];
                        std::snprintf(b, sizeof b, "\\u%04x", c);
                        out += b;
                    } else {
                        out += static_cast<char>(c);
                    }
            }
        }
        out += '"';
    }
    void write(std::string& out) const {
        switch (v_.index()) {
            case 0: out += "null"; break;
            case 1: out += std::get<bool>(v_) ? "true" : "false"; break;
            case 2: {
                const double d = std::get<double>(v_);
                if (!std::isfinite(d)) {
                    out += "null";
                } else if (d == std::floor(d) && std::fabs(d) < 1e15) {
                    out += std::to_string(static_cast<long long>(d));
                } else {
                    char b[32];
                    std::snprintf(b, sizeof b, "%.6g", d);
                    out += b;
                }
                break;
            }
            case 3: quote(out, std::get<std::string>(v_)); break;
            case 4: {
                out += '[';
                bool first = true;
                for (const auto& x : *std::get<std::shared_ptr<Array>>(v_)) {
                    if (!first) out += ',';
                    first = false;
                    x.write(out);
                }
                out += ']';
                break;
            }
            default: {
                out += '{';
                bool first = true;
                for (const auto& [k, x] : *std::get<std::shared_ptr<Object>>(v_)) {
                    if (!first) out += ',';
                    first = false;
                    quote(out, k);
                    out += ':';
                    x.write(out);
                }
                out += '}';
            }
        }
    }
};

}  // namespace spec::json
