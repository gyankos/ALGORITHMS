// formallogic -- the recursive-descent parser of the orchestration language,
// following grammar/Orchestration.g4 rule by rule (each function is named
// after its rule).  GNU GPL v3 or later (see COPYING).
#include <cctype>
#include <fstream>
#include <set>
#include <sstream>

#include <filesystem>
#include <functional>
#include <map>
#include <algorithm>
#include "spec/spec.hpp"
#include "mdf/data.hpp"

namespace spec {

Rational decimal(const std::string& digits) {
    const auto dot = digits.find('.');
    if (dot == std::string::npos) return Rational(mdf::BigInt::parse(digits));
    const std::string frac = digits.substr(dot + 1);
    mdf::BigInt den(1);
    for (std::size_t i = 0; i < frac.size(); ++i) den = den * mdf::BigInt(10);
    return Rational(mdf::BigInt::parse(digits.substr(0, dot) + frac), den);
}

namespace {

// ---------------------------------------------------------------- lexicon

struct Token {
    enum class Kind { id, number, string, symbol, end };
    Kind kind;
    std::string text;  ///< string: unquoted, unescaped
    int line, column;
    std::size_t begin, end;  ///< offsets in the source
    bool raw = false;        ///< string: the text of a `christine { … }` block, as written
};

/// The literal tokens of the grammar: an ID with one of these texts is the
/// keyword, never an ID (as in ANTLR, where literals take precedence).
const std::set<std::string> keywords = {
    "architecture", "embedding", "bigram", "numberbatch", "average", "tariff", "per", "step", "threshold",
    "synchronisation", "automatic", "none", "arithmetic", "machine", "ontology", "concept", "LIST", "CONCEPT", "STRING", "DOUBLE",
    "INTEGER", "BOOLEAN", "DATE", "YEAR", "MONTH", "DAY", "WEEK", "location", "var", "in", "exact", "inf",
    "service", "at", "local", "record", "function", "requires", "ensures", "result", "bounds", "skip", "if",
    "else", "while", "atomic", "return", "call", "probe", "true", "false", "intent", "pathways", "require",
    "forbid", "disable", "leadsto", "property", "deadlockfree", "always", "possibly", "eventually", "tt", "ff",
    "or", "and", "event", "action", "link", "equations", "mu", "nu", "generate", "traces", "length", "where",
    "tbox", "bound", "sub", "equiv", "disjoint", "functional", "irreflexive", "disjointroles", "subrole", "then", "key",
    "entails", "witness", "top", "bottom", "not", "some", "only", "atleast", "atmost", "exactly", "inverse",
    "concurrency", "polyadic", "interleaving", "together", "christine", "type", "match", "is", "unreachable"};

/// The Declare templates (Bergami, GRADES-NDA 2023, Table 1; Poly-DECLARE, ComSIS, Fig. 1b).
const std::set<std::string> templates = {
    "Init", "End", "Existence", "Absence", "Exactly", "Precedence", "ChainPrecedence", "Response",
    "ChainResponse", "RespExistence", "CoExistence", "Succession", "ChainSuccession", "AltResponse",
    "AltPrecedence", "Choice", "ExclChoice", "NotCoExistence", "NotSuccession"};
const std::set<std::string> unary_templates = {"Init", "End", "Existence", "Absence", "Exactly"};
/// plain-English names of templates (the template they stand for)
const std::map<std::string, std::string> template_aliases = {
    {"must_follow", "Response"},              // each A is followed, later, by a B
    {"must_precede", "Precedence"},           // no B before an A
    {"mutually_exclusive", "NotCoExistence"}, // not both A and B in a run
    {"must_happen", "Existence"},             // A happens in every run
};

std::vector<Token> lex(const std::string& src) {
    std::vector<Token> out;
    int line = 1, col = 1;
    std::size_t i = 0;
    auto advance = [&](std::size_t n) {
        for (std::size_t k = 0; k < n && i < src.size(); ++k, ++i) {
            if (src[i] == '\n') {
                ++line;
                col = 1;
            } else {
                ++col;
            }
        }
    };
    static const char* multi[] = {"<->", ":=", "->", "<=", ">=", "==", "=>", "!=", "&&", "||"};
    while (i < src.size()) {
        const char c = src[i];
        if (std::isspace(static_cast<unsigned char>(c))) {
            advance(1);
            continue;
        }
        if (src.compare(i, 2, "//") == 0) {
            while (i < src.size() && src[i] != '\n' && src[i] != '\r') advance(1);
            continue;
        }
        if (src.compare(i, 2, "/*") == 0) {
            const int l = line, cc = col;
            const auto e = src.find("*/", i + 2);
            if (e == std::string::npos) throw ParseError(l, cc, "unterminated comment", i);
            advance(e + 2 - i);
            continue;
        }
        Token t{Token::Kind::symbol, "", line, col, i, i};
        if (std::isalpha(static_cast<unsigned char>(c)) || c == '_') {
            std::size_t j = i;
            while (j < src.size() && (std::isalnum(static_cast<unsigned char>(src[j])) || src[j] == '_')) ++j;
            t.kind = Token::Kind::id;
            t.text = src.substr(i, j - i);
            advance(j - i);
            if (t.text == "christine") {
                // christine { … }: the module's text, raw (Christine's syntax), up to the matching brace
                std::size_t k = i;
                while (k < src.size() && std::isspace(static_cast<unsigned char>(src[k]))) ++k;
                if (k < src.size() && src[k] == '{') {
                    t.end = i;
                    out.push_back(t);
                    advance(k - i);
                    const int l = line, cc = col;
                    std::size_t q = k + 1;
                    int depth = 1;
                    while (q < src.size() && depth > 0) {
                        if (src.compare(q, 2, "(*") == 0) {
                            int d = 1;
                            q += 2;
                            while (q < src.size() && d > 0) {
                                if (src.compare(q, 2, "(*") == 0) ++d, q += 2;
                                else if (src.compare(q, 2, "*)") == 0) --d, q += 2;
                                else ++q;
                            }
                            continue;
                        }
                        if (src[q] == '"') {
                            ++q;
                            while (q < src.size() && src[q] != '"') ++q;
                            ++q;
                            continue;
                        }
                        if (src[q] == '{') ++depth;
                        else if (src[q] == '}') --depth;
                        ++q;
                    }
                    if (depth > 0) throw ParseError(l, cc, "unterminated christine block", k);
                    Token b{Token::Kind::string, src.substr(k + 1, q - k - 2), l, cc, k + 1, q - 1, true};
                    advance(q - i);
                    b.end = q - 1;
                    out.push_back(b);
                    continue;
                }
            }
        } else if (std::isdigit(static_cast<unsigned char>(c))) {
            std::size_t j = i;
            while (j < src.size() && std::isdigit(static_cast<unsigned char>(src[j]))) ++j;
            if (j + 1 < src.size() && src[j] == '.' && std::isdigit(static_cast<unsigned char>(src[j + 1]))) {
                ++j;
                while (j < src.size() && std::isdigit(static_cast<unsigned char>(src[j]))) ++j;
            }
            t.kind = Token::Kind::number;
            t.text = src.substr(i, j - i);
            advance(j - i);
        } else if (c == '"') {
            std::size_t j = i + 1;
            std::string s;
            while (j < src.size() && src[j] != '"') {
                if (src[j] == '\\' && j + 1 < src.size() && (src[j + 1] == '"' || src[j + 1] == '\\')) ++j;
                else if (src[j] == '\\') throw ParseError(line, col, "bad escape in string", i);
                s += src[j++];
            }
            if (j >= src.size()) throw ParseError(line, col, "unterminated string", i);
            t.kind = Token::Kind::string;
            t.text = s;
            advance(j + 1 - i);
        } else {
            bool found = false;
            for (const char* s : multi)
                if (src.compare(i, std::char_traits<char>::length(s), s) == 0) {
                    t.text = s;
                    advance(t.text.size());
                    found = true;
                    break;
                }
            if (!found) {
                if (std::string("{}()[];:,.=<>+-*/!|_@").find(c) == std::string::npos)
                    throw ParseError(line, col, std::string("unexpected character '") + c + "'", i);
                t.text = std::string(1, c);
                advance(1);
            }
        }
        t.end = i;
        out.push_back(t);
    }
    out.push_back(Token{Token::Kind::end, "<EOF>", line, col, i, i});
    return out;
}

// ---------------------------------------------------------------- the parser

}  // namespace
void resolve_data(Specification& s);
void infer_ontologies(Specification& s);
namespace {

class Parser {
public:
    Parser(const std::string& src) : src_(src), toks_(lex(src)) {}

    // specification : 'architecture' ID ';' declaration* EOF ;
    Specification specification() {
        Specification s;
        decls_ = &s.declarations;
        expect("architecture");
        s.name = id();
        expect(";");
        while (!at_end()) declaration(s);
        for (auto& [k, v] : field_types_) s.field_datatypes[k] = v;
        spec::resolve_data(s);
        spec::infer_ontologies(s);
        return s;
    }

private:
    const std::string& src_;
    std::vector<Token> toks_;
    std::size_t p_ = 0;
    std::vector<Declaration>* decls_ = nullptr;
    std::string ontology_;  ///< the ontology being parsed
    std::string concept_name_;
    Service* service_ = nullptr;  ///< the service being parsed (a match's variables are its locals)
    std::vector<std::pair<std::size_t, std::size_t>> data_fields_;  ///< in the ontology being parsed: data types, as STRING
    std::map<std::string, std::string> field_types_;
    int matches_ = 0;
    /// `x, ok := f(…)`: the second statement (x := checked f(…)), after the first (ok := defined f(…))
    std::vector<Statement> pending_;
    /// the ok variables of a function's `x, ok := f(…)`, with their lines: each must be tested
    std::vector<std::pair<std::string, int>> oks_;

    /// Record a declaration from `begin` (an offset) to the last token read.
    void note(const std::string& kind, const std::string& name, std::size_t begin) {
        if (decls_) decls_->push_back(Declaration{kind, name, begin, p_ > 0 ? toks_[p_ - 1].end : begin});
    }

    const Token& peek(std::size_t k = 0) const { return toks_[std::min(p_ + k, toks_.size() - 1)]; }
    bool at_end() const { return peek().kind == Token::Kind::end; }
    /// The current token is the literal `lit` (a keyword or a symbol).
    bool is(const std::string& lit, std::size_t k = 0) const {
        const Token& t = peek(k);
        return (t.kind == Token::Kind::symbol || t.kind == Token::Kind::id) && t.text == lit;
    }
    bool accept(const std::string& lit) {
        if (!is(lit)) return false;
        ++p_;
        return true;
    }
    [[noreturn]] void fail(const std::string& what) const {
        const Token& t = peek();
        throw ParseError(t.line, t.column, what + ", found " + (t.kind == Token::Kind::string ? "\"" + t.text + "\"" : "'" + t.text + "'"), t.begin);
    }
    const Token& expect(const std::string& lit) {
        if (!is(lit)) fail("expected '" + lit + "'");
        return toks_[p_++];
    }
    /// ID ('.' ID)* '(' ahead
    bool qualified_call() const {
        std::size_t k = 1;
        while (is(".", k) && peek(k + 1).kind == Token::Kind::id) k += 2;
        return is("(", k);
    }
    bool is_id(std::size_t k = 0) const { return peek(k).kind == Token::Kind::id && !keywords.contains(peek(k).text); }
    std::string id() {
        if (!is_id()) fail("expected an identifier");
        return toks_[p_++].text;
    }
    std::string string() {
        if (peek().kind != Token::Kind::string) fail("expected a string");
        return toks_[p_++].text;
    }

    // declaration : embedding | tariff | threshold | synchronisation | ontology | location | service | intent | pathways | property ;
    void declaration(Specification& s) {
        if (is("embedding")) embedding(s);
        else if (is("tariff")) {
            // tariff : 'tariff' number 'per' 'step' ';' ;
            ++p_;
            s.tariff = number();
            expect("per");
            expect("step");
            expect(";");
        } else if (is("threshold")) {
            // threshold : 'threshold' number ';' ;
            ++p_;
            s.threshold = number().to_double();
            expect(";");
        } else if (is("synchronisation")) {
            // synchronisation : 'synchronisation' ('automatic' | 'none') ';' ;
            ++p_;
            if (accept("automatic")) s.automatic_sync = true;
            else if (accept("none")) s.automatic_sync = false;
            else fail("expected 'automatic' or 'none'");
            expect(";");
        } else if (is("arithmetic")) {
            // arithmetic : 'arithmetic' ('machine' | 'exact') ';' ;
            ++p_;
            if (accept("machine")) s.machine_arithmetic = true;
            else if (accept("exact")) s.machine_arithmetic = false;
            else fail("expected 'machine' or 'exact'");
            expect(";");
        } else if (is("ontology")) s.ontologies.push_back(ontology());
        else if (is("location")) s.locations.push_back(location());
        else if (is("service")) s.services.push_back(service());
        else if (is("intent")) {
            const std::size_t b = peek().begin;
            s.intents.push_back(intent());
            note("intent", s.intents.back().name, b);
        } else if (is("pathways")) pathways(s);
        else if (is("property")) {
            const std::size_t b = peek().begin;
            s.properties.push_back(property());
            note("property", s.properties.back().name, b);
        } else if (is("equations")) equations(s);
        else if (is("generate")) {
            const std::size_t b = peek().begin;
            s.generates.push_back(generate());
            note("generate", s.generates.back().source, b);
        } else if (is("tbox")) {
            const std::size_t b = peek().begin;
            tbox(s);
            note("tbox", "tbox", b);
        }
        else if (is("christine")) {
            // christine : 'christine' ( '{' … '}' | STRING ';' ) ;   (an optional extension: a Christine module)
            const std::size_t b = peek().begin;
            ++p_;
            if (peek().kind != Token::Kind::string) fail("expected a Christine module ({ … }) or its file (a string)");
            const Token& t = toks_[p_++];
            ChristineModule m;
            m.begin = t.begin;
            if (t.raw) m.text = t.text;
            else {
                m.file = t.text;
                expect(";");
            }
            s.christine.push_back(m);
            note("christine", m.file.empty() ? "christine" : m.file, b);
        }
        else if (is("type")) {
            const std::size_t b = peek().begin;
            s.types.push_back(type_decl());
            note("type", s.types.back().name, b);
        }
        else if (accept("concurrency")) {
            // concurrency : 'concurrency' ('polyadic' | 'interleaving') ';' ;
            if (accept("polyadic")) s.polyadic = true;
            else if (accept("interleaving")) s.polyadic = false;
            else fail("expected 'polyadic' or 'interleaving'");
            expect(";");
        }
        else fail("expected a declaration");
    }

    // embedding : 'embedding' ('bigram' | 'numberbatch' STRING 'average'?) ';' ;
    void embedding(Specification& s) {
        expect("embedding");
        if (accept("bigram")) s.numberbatch = false;
        else if (accept("numberbatch")) {
            s.numberbatch = true;
            s.numberbatch_file = string();
            s.average = accept("average");
        } else {
            fail("expected 'bigram' or 'numberbatch'");
        }
        expect(";");
    }

    // ontology : 'ontology' STRING '{' concept* '}' ;
    OntologyDecl ontology() {
        const std::size_t whole = peek().begin;
        expect("ontology");
        const std::size_t begin = peek().begin;
        OntologyDecl o;
        o.name = string();
        ontology_ = o.name;
        data_fields_.clear();
        expect("{");
        while (is("concept")) concept_();
        const Token& close = expect("}");
        // (its fields of a data type: STRING to the ontology's parser)
        o.text.clear();
        std::size_t at = begin;
        for (const auto& [b, e] : data_fields_) {
            o.text += src_.substr(at, b - at) + "STRING";
            at = e;
        }
        o.text += src_.substr(at, close.end - at);
        o.written = src_.substr(begin, close.end - begin);
        note("ontology", o.name, whole);
        return o;
    }
    // concept : 'concept' STRING '{' fieldDecl* '}' ;
    void concept_() {
        const std::size_t b = peek().begin;
        expect("concept");
        concept_name_ = string();
        expect("{");
        while (peek().kind == Token::Kind::string) field_decl();
        expect("}");
        note("concept", ontology_ + "/" + concept_name_, b);
    }
    // fieldDecl : STRING ':' 'LIST'? (nativeType | 'CONCEPT' STRING) ;
    void field_decl() {
        const std::size_t b = peek().begin;
        const std::string n = string();
        expect(":");
        accept("LIST");
        if (accept("CONCEPT")) string();
        else if (is_id() && !onto::native_type(peek().text)) {
            // a data type: to the ontology an opaque STRING (its alignment), to the records its values
            const Token& t = toks_[p_++];
            data_fields_.emplace_back(t.begin, t.end);
            field_types_[ontology_ + "/" + concept_name_ + "." + n] = t.text;
        } else native_type();
        note("field", ontology_ + "/" + concept_name_ + "." + n, b);
    }
    // nativeType : 'STRING' | 'DOUBLE' | 'INTEGER' | 'BOOLEAN' | 'DATE' | 'YEAR' | 'MONTH' | 'DAY' | 'WEEK' ;
    onto::NativeType native_type() {
        static const std::set<std::string> names = {"STRING", "DOUBLE", "INTEGER", "BOOLEAN", "DATE", "YEAR", "MONTH", "DAY", "WEEK"};
        if (peek().kind != Token::Kind::id || !names.contains(peek().text)) fail("expected a native type");
        return *onto::native_type(toks_[p_++].text);
    }

    // typeRef : nativeType | ID | '(' typeRef ('*' typeRef)+ ')' ;   (a data type: a structured value)
    std::pair<onto::NativeType, std::string> type_ref() {
        if (peek().kind == Token::Kind::id && onto::native_type(peek().text) && !is("(")) {
            static const std::set<std::string> names = {"STRING", "DOUBLE", "INTEGER", "BOOLEAN", "DATE", "YEAR", "MONTH", "DAY", "WEEK"};
            if (names.contains(peek().text)) return {native_type(), ""};
        }
        if (accept("(")) {
            std::string t = "(";
            do {
                const auto [n, d] = type_ref();
                t += (t.size() > 1 ? " * " : "") + (d.empty() ? std::string(onto::to_string(n)) : d);
            } while (accept("*"));
            expect(")");
            return {onto::NativeType::STRING, t + ")"};
        }
        if (is_id()) return {onto::NativeType::STRING, id()};
        fail("expected a type (a native type, a data type, or a tuple type)");
    }
    // typeDecl : 'type' ID '=' ( ctor ('|' ctor)* | typeRef ) ';' ;   ctor : ID ('(' typeRef (',' typeRef)* ')')? ;
    TypeDecl type_decl() {
        TypeDecl t;
        t.line = expect("type").line;
        t.name = id();
        expect("=");
        if (is("(")) {
            const auto [n, d] = type_ref();
            // a tuple type: its components
            std::string inner = d.substr(1, d.size() - 2);
            std::size_t from = 0;
            int depth = 0;
            for (std::size_t i = 0; i <= inner.size(); ++i) {
                if (i < inner.size() && inner[i] == '(') ++depth;
                if (i < inner.size() && inner[i] == ')') --depth;
                if (i == inner.size() || (depth == 0 && inner.compare(i, 3, " * ") == 0)) {
                    t.tuple.push_back(inner.substr(from, i - from));
                    from = i + 3;
                }
            }
            (void)n;
        } else {
            accept("|");
            do {
                TypeDecl::Ctor c;
                c.name = id();
                if (accept("(")) {
                    do {
                        const auto [n, d] = type_ref();
                        c.payload.push_back(d.empty() ? std::string(onto::to_string(n)) : d);
                    } while (accept(","));
                    expect(")");
                }
                t.ctors.push_back(c);
            } while (accept("|"));
        }
        expect(";");
        return t;
    }

    // location : 'location' ID ('{' variable* '}' | ';') ;
    Location location() {
        const std::size_t b = peek().begin;
        expect("location");
        Location l;
        l.name = id();
        if (accept(";")) {
            note("location", l.name, b);
            return l;
        }
        expect("{");
        while (is("var")) {
            const std::size_t vb = peek().begin;
            l.variables.push_back(variable());
            note("variable", l.name + "." + l.variables.back().name, vb);
        }
        expect("}");
        note("location", l.name, b);
        return l;
    }
    // variable : 'var' ID ':' nativeType ('=' number)? ('in' interval)? 'exact'? ';' ;
    Variable variable() {
        expect("var");
        Variable v;
        v.name = id();
        expect(":");
        std::tie(v.type, v.datatype) = type_ref();
        if (accept("=")) {
            if (v.datatype.empty() || peek().kind == Token::Kind::number || is("-")) v.init = number();
            else {
                // a structured value: its text up to 'in', 'exact' or ';'
                const std::size_t b = peek().begin;
                int depth = 0;
                while (!at_end() && !(depth == 0 && (is(";") || is("in") || is("exact")))) {
                    if (is("(")) ++depth;
                    if (is(")")) --depth;
                    ++p_;
                }
                v.init_data = src_.substr(b, toks_[p_ - 1].end - b);
                try {
                    (void)mdf::parse_value(v.init_data);
                } catch (const std::exception&) {
                    fail("expected a value of " + v.datatype);
                }
            }
        }
        if (accept("in")) v.range = interval();
        v.exact = accept("exact");
        expect(";");
        return v;
    }
    // interval : ('[' | '(') bound ',' bound (']' | ')') ;
    // bound    : number | '-'? 'inf' ;
    Interval interval() {
        bool lo_open;
        if (accept("[")) lo_open = false;
        else if (accept("(")) lo_open = true;
        else fail("expected '[' or '('");
        auto bound = [&]() -> std::optional<std::pair<bool, Rational>> {  // nullopt: ±inf
            if (accept("inf")) return std::nullopt;
            if (is("-") && is("inf", 1)) {
                p_ += 2;
                return std::nullopt;
            }
            return std::pair{true, number()};
        };
        const auto lo = bound();
        expect(",");
        const auto hi = bound();
        bool hi_open;
        if (accept("]")) hi_open = false;
        else if (accept(")")) hi_open = true;
        else fail("expected ']' or ')'");
        using mdf::absint::Bound;
        const Bound l = lo ? (lo_open ? Bound::open_at(lo->second) : Bound::closed(lo->second)) : Bound::minus_infinity();
        const Bound h = hi ? (hi_open ? Bound::open_at(hi->second) : Bound::closed(hi->second)) : Bound::plus_infinity();
        return Interval(l, h);
    }
    // number : '-'? NUMBER ;
    Rational number() {
        const bool neg = accept("-");
        if (peek().kind != Token::Kind::number) fail("expected a number");
        const Rational q = decimal(toks_[p_++].text);
        return neg ? -q : q;
    }

    // service : 'service' ID 'at' ID ('ontology' STRING)? '{' member* '}' ;
    // member  : local | record | function ;
    Service service() {
        const std::size_t sb = peek().begin;
        expect("service");
        Service s;
        service_ = &s;
        s.name = id();
        expect("at");
        s.location = id();
        if (accept("ontology")) s.ontology = string();
        expect("{");
        while (!is("}")) {
            const std::size_t mb = peek().begin;
            if (accept("local")) {
                // local : 'local' ID ':' nativeType ';' ;
                std::string n = id();
                expect(":");
                const auto [t, d] = type_ref();
                s.locals.emplace_back(n, t);
                if (!d.empty()) s.local_datatypes[n] = d;
                expect(";");
                note("local", s.name + "." + n, mb);
            } else if (accept("record")) {
                // record : 'record' ID ':' STRING ';' ;
                std::string n = id();
                expect(":");
                s.records.emplace_back(n, string());
                expect(";");
                note("record", s.name + "." + n, mb);
            } else if (is("function")) {
                s.functions.push_back(function());
                note("function", s.name + "." + s.functions.back().name, mb);
            } else {
                fail("expected 'local', 'record', 'function' or '}'");
            }
        }
        s.close = peek().begin;
        expect("}");
        note("service", s.name, sb);
        service_ = nullptr;
        return s;
    }

    // function : 'function' ID '(' parameters? ')' ('->' nativeType)? contractItem* (block | ';') ;
    FunctionDecl function() {
        FunctionDecl f;
        f.begin = peek().begin;
        f.line = expect("function").line;
        f.name = id();
        expect("(");
        if (!is(")")) {
            // parameters : parameter (',' parameter)* ;
            do {
                // parameter : ID ':' (nativeType | 'concept' STRING) ;
                Parameter p;
                p.name = id();
                expect(":");
                if (accept("concept")) p.concept_name = string();
                else std::tie(p.type, p.datatype) = type_ref();
                f.params.push_back(p);
            } while (accept(","));
        }
        expect(")");
        if (accept("->")) {
            const auto [t, d] = type_ref();
            f.result_type = t;
            f.result_datatype = d;
        }
        while (is("requires") || is("ensures") || is("bounds")) f.contract.push_back(contract_item());
        if (is(";")) {  // no body: to be generated
            f.has_body = false;
            f.end = toks_[p_++].end;
            return f;
        }
        oks_.clear();
        f.body = block();
        f.end = toks_[p_ - 1].end;
        // a partial function only as `x, ok := f(…)`, and each ok tested
        std::set<std::string> tested;
        check_partial(f.body, tested);
        for (const auto& [ok, line] : oks_)
            if (!tested.contains(ok))
                throw ParseError(line, 1, "in " + f.name + ": " + ok + " is never tested -- whether the partial function was defined must decide what is done with its value");
        if (!oks_.empty()) {
            Guarded g;
            guarded(f.body, g, f.name);
        }
        return f;
    }
    // contractItem : 'requires' ID 'in' interval 'exact'? ';' | 'ensures' 'result' 'in' interval ';' | 'bounds' ID 'in' interval ';' ;
    ContractItem contract_item() {
        ContractItem c;
        if (accept("requires")) {
            c.kind = ContractItem::Kind::requires_;
            c.name = id();
            expect("in");
            c.range = interval();
            c.exact = accept("exact");
        } else if (accept("ensures")) {
            c.kind = ContractItem::Kind::ensures;
            expect("result");
            expect("in");
            c.range = interval();
        } else {
            expect("bounds");
            c.kind = ContractItem::Kind::bounds;
            c.name = id();
            expect("in");
            c.range = interval();
        }
        expect(";");
        return c;
    }

    // block : '{' statement* '}' ;
    std::vector<Statement> block() {
        expect("{");
        std::vector<Statement> ss;
        while (!is("}")) {
            ss.push_back(statement());
            for (auto& x : pending_) ss.push_back(std::move(x));
            pending_.clear();
        }
        expect("}");
        return ss;
    }
    // statement : 'skip' ';' | target ':=' (expression | invocation) ';' | target ',' target ':=' partialApplication ';' | invocation ';'
    //           | 'if' '(' condition ')' block ('else' block)? | 'while' '(' condition ')' block
    //           | 'atomic' block | 'return' expression ';' ;
    Statement statement() {
        Statement s;
        s.line = peek().line;
        if (accept("skip")) {
            expect(";");
        } else if (is("call") || is("probe")) {
            s.kind = Statement::Kind::invoke;
            s.invocation = invocation();
            expect(";");
        } else if (accept("if")) {
            s.kind = Statement::Kind::ite;
            expect("(");
            s.cond = condition();
            expect(")");
            s.body = block();
            if (accept("else")) s.otherwise = block();
        } else if (accept("while")) {
            s.kind = Statement::Kind::loop;
            expect("(");
            s.cond = condition();
            expect(")");
            s.body = block();
        } else if (accept("atomic")) {
            s.kind = Statement::Kind::atomic;
            s.body = block();
        } else if (is("match")) {
            return match_statement();
        } else if (accept("unreachable")) {
            // a trap: an inadmissible step (an impossible case)
            expect(";");
            s.kind = Statement::Kind::assign;
            s.target = Target{"_unreachable", std::nullopt, {"_unreachable"}};
            declare_local("_unreachable", "");
            s.value = builtin(mdf::data::trap(), {}, s.line);
        } else if (accept("return")) {
            s.kind = Statement::Kind::ret;
            s.value = expression();
            expect(";");
        } else if (is_id()) {
            s.target = target();
            if (accept(",")) {
                // x, ok := f(…): a partial function's value and whether it was defined (1) or not (0)
                const Target ok = target();
                const Token& at = peek();
                expect(":=");
                const Expr v = expression();
                expect(";");
                if (!partial(v))
                    throw ParseError(s.line, at.column, "only an application of a partial function (/, idiv, mod, quot, pow, sqrt, root, log, log2, log10, logb, tan, cot, sec, csc, asin, acos, atan2, acosh, atanh, gamma, fact) gives a value and whether it is defined", at.begin);
                if (ok.to_string() == s.target->to_string()) throw ParseError(s.line, at.column, "x, ok := …: two different variables", at.begin);
                Statement d;
                d.kind = Statement::Kind::assign;
                d.line = s.line;
                d.target = ok;
                d.value = builtin(mdf::data::defined(), {v}, s.line);
                s.kind = Statement::Kind::assign;
                s.value = builtin(mdf::data::checked(), {v}, s.line);
                pending_.push_back(s);
                oks_.emplace_back(ok.to_string(), s.line);
                return d;
            }
            expect(":=");
            if (is("call") || is("probe")) {
                s.kind = Statement::Kind::invoke;
                s.invocation = invocation();
            } else {
                s.kind = Statement::Kind::assign;
                s.value = expression();
            }
            expect(";");
        } else {
            fail("expected a statement");
        }
        return s;
    }
    // match : 'match' expression '{' arm+ '}' ;   arm : ( ID '.' ID ('(' pattern (',' pattern)* ')')? | '_' ) '=>' block ;
    // pattern : ID | '_' -- desugared: if (e is T.C) { x := e.0; y := e.1; … } else if … else { _'s block }
    Statement match_statement() {
        const int line = expect("match").line;
        const Expr scrutinee = expression();
        expect("{");
        struct Arm {
            std::string tag;  // "" the wildcard
            std::vector<std::string> vars;
            std::vector<Statement> body;
            int line;
        };
        std::vector<Arm> arms;
        while (!is("}")) {
            Arm a;
            a.line = peek().line;
            if (is("_") || (is_id() && peek().text == "_")) {
                ++p_;
            } else {
                a.tag = id();
                expect(".");
                a.tag += "." + id();
                if (accept("(")) {
                    do a.vars.push_back(id());
                    while (accept(","));
                    expect(")");
                }
            }
            expect("=>");
            a.body = block();
            arms.push_back(std::move(a));
        }
        expect("}");
        ++matches_;
        // the arms, from the last: each an if, the next one its else
        std::vector<Statement> rest;
        for (auto it = arms.rbegin(); it != arms.rend(); ++it) {
            if (it->tag.empty()) {
                rest = it->body;
                continue;
            }
            Statement s;
            s.kind = Statement::Kind::ite;
            s.line = it->line;
            Cond c{Cond::Kind::compare, "==", {builtin(mdf::data::test(it->tag), {scrutinee}, it->line), number_expr(1)}, {}, {}};
            s.cond = c;
            for (std::size_t i = 0; i < it->vars.size(); ++i) {
                if (it->vars[i] == "_") continue;
                declare_local(it->vars[i], "");
                Statement b;
                b.kind = Statement::Kind::assign;
                b.line = it->line;
                b.target = Target{it->vars[i], std::nullopt, {it->vars[i]}};
                b.value = builtin(mdf::data::project(i), {scrutinee}, it->line);
                s.body.push_back(b);
            }
            for (auto& b : it->body) s.body.push_back(b);
            s.otherwise = rest;
            rest = {s};
        }
        if (rest.size() == 1) return rest[0];
        Statement s;  // (only a wildcard)
        s.kind = Statement::Kind::ite;
        s.line = line;
        s.cond = Cond{Cond::Kind::tt, "", {}, {}, {}};
        s.body = rest;
        return s;
    }
    /// a builtin of the structured values applied to its arguments
    /// a partial function's application at the top of e (/ included): defined on part of its arguments
    static bool partial(const Expr& e) {
        static const std::set<std::string> names = {"idiv", "mod",  "quot", "pow",  "sqrt", "root",  "log",   "log2",  "log10", "logb", "tan",
                                                    "cot",  "sec",  "csc",  "asin", "acos", "atan2", "acosh", "atanh", "gamma", "fact"};
        // (total where its argument is a constant: a division or remainder by a nonzero number, a
        // power to a natural number -- x / 2, mod(i, 3), pow(x, 2), and rationals printed as 1 / 4)
        auto nonzero = [](const Expr& k) { return k.kind == Expr::Kind::number && k.value.sign() != 0; };
        if (e.kind == Expr::Kind::binary && e.op == '/') return !nonzero(e.kids[1]);
        if (e.kind != Expr::Kind::apply || e.ext || !names.contains(e.target.name)) return false;
        if ((e.target.name == "idiv" || e.target.name == "mod" || e.target.name == "quot") && e.kids.size() == 2 && nonzero(e.kids[1])) return false;
        if (e.target.name == "pow" && e.kids.size() == 2 && e.kids[1].kind == Expr::Kind::number && e.kids[1].value.sign() >= 0 &&
            e.kids[1].value.is_integer())
            return false;
        return true;
    }
    /// the first partial application inside e, if any
    static const Expr* partial_inside(const Expr& e) {
        if (partial(e)) return &e;
        for (const auto& k : e.kids)
            if (const Expr* p = partial_inside(k)) return p;
        return nullptr;
    }
    static void reads(const Expr& e, std::set<std::string>& out) {
        if (e.kind == Expr::Kind::target) out.insert(e.target.to_string());
        for (const auto& k : e.kids) reads(k, out);
    }
    static void reads(const Cond& c, std::set<std::string>& out) {
        for (const auto& x : c.sides) reads(x, out);
        for (const auto& k : c.kids) reads(k, out);
    }
    /// every partial application is the value of an `x, ok := f(…)` (its arguments free of any);
    /// `tested`: the variables the conditions read
    void check_partial(const std::vector<Statement>& ss, std::set<std::string>& tested) const {
        auto refuse = [&](const Expr& e, int line) {
            throw ParseError(line, 1, to_string(e) + " is a partial function's application: write `v, ok := " + to_string(e) +
                                          ";` and test ok before using v");
        };
        auto in_expr = [&](const Expr& e, int line) {
            if (const Expr* p = partial_inside(e)) refuse(*p, line);
        };
        std::function<void(const Cond&, int)> in_cond = [&](const Cond& c, int line) {
            for (const auto& x : c.sides) in_expr(x, line);
            for (const auto& k : c.kids) in_cond(k, line);
        };
        for (const auto& st : ss) {
            switch (st.kind) {
                case Statement::Kind::assign:
                    if (st.value.kind == Expr::Kind::apply && st.value.ext &&
                        (st.value.ext->builtin == mdf::Extern::Builtin::checked || st.value.ext->builtin == mdf::Extern::Builtin::defined) &&
                        st.value.kids.size() == 1) {
                        for (const auto& k : st.value.kids[0].kids) in_expr(k, st.line);
                    } else {
                        in_expr(st.value, st.line);
                    }
                    break;
                case Statement::Kind::ret: in_expr(st.value, st.line); break;
                case Statement::Kind::invoke:
                    if (st.invocation) {
                        for (const auto& a : st.invocation->args) in_expr(a, st.line);
                        for (const auto& [n, a] : st.invocation->named) in_expr(a, st.line);
                    }
                    break;
                case Statement::Kind::ite:
                case Statement::Kind::loop:
                    in_cond(st.cond, st.line);
                    reads(st.cond, tested);
                    break;
                default: break;
            }
            check_partial(st.body, tested);
            check_partial(st.otherwise, tested);
        }
    }

    // ---------------------------------------------------------------- x, ok := f(…): x read only where ok is 1
    //
    // A forward dataflow analysis of the function: at each point, the variables bound to a partial
    // function's result (x ↦ its ok) and what the tests on the way say of each ok (1, 0, or not
    // known).  A read of a bound x where its ok is not known to be 1 is refused; assigning x
    // anything else unbinds it, assigning ok forgets what was known.  The tests that decide an ok:
    // ok == 1, ok != 0, ok > 0, ok >= 1 (and their negations, on the other branch), alone or in a
    // conjunction (on its true branch); branches join (what both say), loops to a fixpoint.
    struct Guarded {
        std::map<std::string, std::string> bound;  ///< x ↦ its ok
        std::map<std::string, int> known;          ///< ok ↦ 1 or 0 (absent: not known)
        std::string last_ok;                       ///< ok := defined(…), just before x := checked(…)
        bool reachable = true;
        bool operator==(const Guarded& o) const { return bound == o.bound && known == o.known && reachable == o.reachable; }
    };
    static Guarded join(const Guarded& a, const Guarded& b) {
        if (!a.reachable) return b;
        if (!b.reachable) return a;
        Guarded r;
        r.bound = a.bound;
        for (const auto& [x, ok] : b.bound) r.bound.emplace(x, ok);  // (bound on one way: bound)
        for (const auto& [ok, v] : a.known)
            if (auto it = b.known.find(ok); it != b.known.end() && it->second == v) r.known[ok] = v;
        return r;
    }
    /// what `c` (or its negation) says of the oks
    static void refine(const Cond& c, bool truth, Guarded& g) {
        if (c.kind == Cond::Kind::negation && c.kids.size() == 1) return refine(c.kids[0], !truth, g);
        if (c.kind == Cond::Kind::conjunction && truth) {
            for (const auto& k : c.kids) refine(k, true, g);
            return;
        }
        if (c.kind == Cond::Kind::disjunction && !truth) {
            for (const auto& k : c.kids) refine(k, false, g);
            return;
        }
        if (c.kind != Cond::Kind::compare || c.sides.size() != 2) return;
        const Expr *v = &c.sides[0], *k = &c.sides[1];
        std::string op = c.op;
        if (v->kind != Expr::Kind::target) {
            std::swap(v, k);
            op = op == "<" ? ">" : op == ">" ? "<" : op == "<=" ? ">=" : op == ">=" ? "<=" : op;
        }
        if (v->kind != Expr::Kind::target || k->kind != Expr::Kind::number) return;
        const std::string ok = v->target.to_string();
        bool one;  // does the test hold exactly when ok is 1 (ok being 0 or 1)?
        const mdf::Number& n = k->value;
        if ((op == "==" && n == mdf::Number(1)) || (op == "!=" && n.is_zero()) || (op == ">" && n.is_zero()) || (op == ">=" && n == mdf::Number(1)))
            one = true;
        else if ((op == "==" && n.is_zero()) || (op == "!=" && n == mdf::Number(1)) || (op == "<" && n == mdf::Number(1)) || (op == "<=" && n.is_zero()))
            one = false;
        else
            return;
        g.known[ok] = (one == truth) ? 1 : 0;
    }
    static void read_vars(const Expr& e, std::vector<std::string>& out) {
        if (e.kind == Expr::Kind::target) out.push_back(e.target.to_string());
        for (const auto& k : e.kids) read_vars(k, out);
    }
    static void read_vars(const Cond& c, std::vector<std::string>& out) {
        for (const auto& x : c.sides) read_vars(x, out);
        for (const auto& k : c.kids) read_vars(k, out);
    }
    static void check_reads(const std::vector<std::string>& vs, const Guarded& g, int line, const std::string& fn) {
        if (!g.reachable) return;
        for (const auto& x : vs) {
            auto it = g.bound.find(x);
            if (it == g.bound.end()) continue;
            auto k = g.known.find(it->second);
            if (k != g.known.end() && k->second == 1) continue;
            throw ParseError(line, 1, "in " + fn + ": " + x + " is read where " + it->second +
                                          " may be 0 (the partial function undefined): test " + it->second + " == 1 first");
        }
    }
    static void assigned(const std::string& t, Guarded& g) {
        g.bound.erase(t);
        g.known.erase(t);
    }
    void guarded(const std::vector<Statement>& ss, Guarded& g, const std::string& fn) const {
        for (const auto& st : ss) {
            if (!g.reachable) return;
            switch (st.kind) {
                case Statement::Kind::assign: {
                    const std::string t = st.target->to_string();
                    const auto* ext = st.value.kind == Expr::Kind::apply ? st.value.ext.get() : nullptr;
                    if (ext && ext->builtin == mdf::Extern::Builtin::defined) {
                        std::vector<std::string> vs;
                        for (const auto& k : st.value.kids) read_vars(k, vs);
                        check_reads(vs, g, st.line, fn);
                        assigned(t, g);
                        g.last_ok = t;
                        break;
                    }
                    std::vector<std::string> vs;
                    read_vars(st.value, vs);
                    check_reads(vs, g, st.line, fn);
                    assigned(t, g);
                    if (ext && ext->builtin == mdf::Extern::Builtin::checked && !g.last_ok.empty()) g.bound[t] = g.last_ok;
                    g.last_ok.clear();
                    break;
                }
                case Statement::Kind::ret: {
                    std::vector<std::string> vs;
                    read_vars(st.value, vs);
                    check_reads(vs, g, st.line, fn);
                    g.reachable = false;
                    break;
                }
                case Statement::Kind::invoke: {
                    std::vector<std::string> vs;
                    if (st.invocation) {
                        for (const auto& a : st.invocation->args) read_vars(a, vs);
                        for (const auto& [n, a] : st.invocation->named) read_vars(a, vs);
                    }
                    check_reads(vs, g, st.line, fn);
                    if (st.target) assigned(st.target->to_string(), g);
                    break;
                }
                case Statement::Kind::ite: {
                    std::vector<std::string> vs;
                    read_vars(st.cond, vs);
                    check_reads(vs, g, st.line, fn);
                    Guarded t = g, e = g;
                    refine(st.cond, true, t);
                    refine(st.cond, false, e);
                    guarded(st.body, t, fn);
                    guarded(st.otherwise, e, fn);
                    g = join(t, e);
                    break;
                }
                case Statement::Kind::loop: {
                    Guarded entry = g;
                    for (int round = 0; round < 64; ++round) {
                        std::vector<std::string> vs;
                        read_vars(st.cond, vs);
                        check_reads(vs, entry, st.line, fn);
                        Guarded body = entry;
                        refine(st.cond, true, body);
                        guarded(st.body, body, fn);
                        const Guarded next = join(g, body);
                        if (next == entry) break;
                        entry = next;
                    }
                    g = entry;
                    refine(st.cond, false, g);
                    break;
                }
                case Statement::Kind::atomic: guarded(st.body, g, fn); break;
                default: break;
            }
        }
    }

    static Expr builtin(std::shared_ptr<const mdf::Extern> x, std::vector<Expr> args, int line) {
        Expr e;
        e.kind = Expr::Kind::apply;
        e.target.name = x->name;
        e.target.path = {x->name};
        e.kids = std::move(args);
        e.ext = std::move(x);
        e.line = line;
        return e;
    }
    static Expr number_expr(long v) {
        Expr e;
        e.kind = Expr::Kind::number;
        e.value = Rational(mdf::BigInt(static_cast<long long>(v)));
        return e;
    }
    /// a variable a match binds: a local of the service (declared if it is not)
    void declare_local(const std::string& n, const std::string& datatype) {
        if (!service_) return;
        for (const auto& [m, t] : service_->locals)
            if (m == n) return;
        service_->locals.emplace_back(n, onto::NativeType::STRING);
        service_->local_datatypes[n] = datatype.empty() ? "any" : datatype;
    }

    // target : ID ('.' (ID | STRING | 'result'))* ;   (a '.' followed by a number: a projection, not a field)
    Target target() {
        Target t;
        t.name = id();
        t.path.push_back(t.name);
        while (is(".") && peek(1).kind != Token::Kind::number && accept("."))
            t.path.push_back(peek().kind == Token::Kind::string ? string() : accept("result") ? std::string("result") : id());
        if (t.path.size() > 1) t.field = t.path[1];
        return t;
    }
    // invocation : 'call' ID '.' ID '(' arguments? ')' | 'probe' STRING '(' namedArguments? ')' ;
    Invocation invocation() {
        Invocation v;
        if (accept("call")) {
            v.service = id();
            expect(".");
            v.function = id();
            expect("(");
            if (!is(")")) v.args = arguments();
            expect(")");
        } else {
            expect("probe");
            v.probe = true;
            v.function = string();
            expect("(");
            if (!is(")")) {
                // namedArguments : namedArgument (',' namedArgument)* ;  namedArgument : ID '=' expression ;
                do {
                    std::string n = id();
                    expect("=");
                    v.named.emplace_back(n, expression());
                } while (accept(","));
            }
            expect(")");
        }
        return v;
    }
    // arguments : expression (',' expression)* ;
    std::vector<Expr> arguments() {
        std::vector<Expr> a{expression()};
        while (accept(",")) a.push_back(expression());
        return a;
    }

    // condition : conjunction ('||' conjunction)* ;
    Cond condition() {
        Cond c = conjunction();
        if (!is("||")) return c;
        Cond d{Cond::Kind::disjunction, "", {}, {}, {c}};
        while (accept("||")) d.kids.push_back(conjunction());
        return d;
    }
    // conjunction : negation ('&&' negation)* ;
    Cond conjunction() {
        Cond c = negation();
        if (!is("&&")) return c;
        Cond d{Cond::Kind::conjunction, "", {}, {}, {c}};
        while (accept("&&")) d.kids.push_back(negation());
        return d;
    }
    // negation : '!' negation | comparison ;
    Cond negation() {
        if (accept("!")) return Cond{Cond::Kind::negation, "", {}, {}, {negation()}};
        return comparison();
    }
    // comparison : 'true' | 'false' | expression relop expression | expression 'in' interval | '(' condition ')' ;
    // The ambiguity of '(' (a parenthesised condition, or an expression):
    // ANTLR's adaptive prediction picks the alternative that parses; so do we,
    // by backtracking.
    Cond comparison() {
        if (accept("true")) return Cond{Cond::Kind::tt, "", {}, {}, {}};
        if (accept("false")) return Cond{Cond::Kind::ff, "", {}, {}, {}};
        if (is("(")) {
            const std::size_t save = p_;
            try {
                ++p_;
                Cond c = condition();
                expect(")");
                if (!is_relop() && !is_arith() && !is("in")) return c;
            } catch (const ParseError&) {
            }
            p_ = save;
        }
        Cond c{Cond::Kind::compare, "", {expression()}, {}, {}};
        if (accept("is")) {
            // e is Type.Ctor: the tag of a structured value
            std::string tag = id();
            expect(".");
            tag += "." + id();
            const int line = c.sides[0].line;
            return Cond{Cond::Kind::compare, "==", {builtin(mdf::data::test(tag), {c.sides[0]}, line), number_expr(1)}, {}, {}};
        }
        if (accept("in")) {
            c.kind = Cond::Kind::member;
            c.range = interval();
            return c;
        }
        if (!is_relop()) fail("expected a comparison or 'in'");
        c.op = toks_[p_++].text;
        c.sides.push_back(expression());
        return c;
    }
    bool is_relop() const { return is("<") || is("<=") || is("==") || is("!=") || is(">=") || is(">"); }
    bool is_arith() const { return is("+") || is("-") || is("*") || is("/"); }

    // expression : term (('+' | '-') term)* ;
    Expr expression() {
        Expr e = term();
        while (is("+") || is("-")) {
            const char op = toks_[p_++].text[0];
            Expr b{Expr::Kind::binary, {}, {}, op, {e, term()}, e.line};
            e = b;
        }
        return e;
    }
    // term : factor (('*' | '/') factor)* ;
    Expr term() {
        Expr e = factor();
        while (is("*") || is("/")) {
            const char op = toks_[p_++].text[0];
            Expr b{Expr::Kind::binary, {}, {}, op, {e, factor()}, e.line};
            e = b;
        }
        return e;
    }
    // factor : '-' factor | NUMBER | ID '(' arguments? ')' | target | '(' expression ')' ;
    Expr factor() {
        Expr e;
        e.line = peek().line;
        if (accept("-")) {
            e.kind = Expr::Kind::neg;
            e.kids.push_back(factor());
        } else if (peek().kind == Token::Kind::number) {
            e.kind = Expr::Kind::number;
            e.decimal = toks_[p_].text.find('.') != std::string::npos;
            e.value = decimal(toks_[p_++].text);
        } else if (is_id() && qualified_call()) {
            // ID ('.' ID)* '(': a function of the language, or of a Christine module (M.f)
            e.kind = Expr::Kind::apply;
            e.target.name = id();
            while (accept(".")) e.target.name += "." + toks_[p_++].text;
            expect("(");
            if (!is(")")) e.kids = arguments();
            expect(")");
        } else if (is_id()) {
            e.kind = Expr::Kind::target;
            e.target = target();
        } else if (accept("(")) {
            // (e), a tuple (e1, …, en), the unit ()
            if (accept(")")) return projections(builtin(mdf::data::construct("", 0), {}, e.line));
            e = expression();
            if (is(",")) {
                std::vector<Expr> xs{e};
                while (accept(",")) xs.push_back(expression());
                expect(")");
                const std::size_t n = xs.size();
                auto x = mdf::data::construct("", n);
                return projections(builtin(x, std::move(xs), e.line));
            }
            expect(")");
        } else {
            fail("expected an expression");
        }
        return projections(e);
    }
    /// e.i …: projections (from 0) of a tuple or of a tagged value's payload ("e.0.1" lexes 0.1)
    Expr projections(Expr e) {
        while (is(".") && peek(1).kind == Token::Kind::number) {
            ++p_;
            const std::string n = toks_[p_++].text;
            std::size_t from = 0;
            while (from <= n.size()) {
                const auto dot = n.find('.', from);
                const std::string part = n.substr(from, dot == std::string::npos ? std::string::npos : dot - from);
                if (part.empty() || part.find_first_not_of("0123456789") != std::string::npos) fail("expected a field's index (0, 1, …)");
                e = builtin(mdf::data::project(std::stoul(part)), {e}, e.line);
                if (dot == std::string::npos) break;
                from = dot + 1;
            }
        }
        return e;
    }

    // intent : 'intent' ID ':' ID ('.' ID)? '(' (number (',' number)*)? ')' ';' ;
    Intent intent() {
        expect("intent");
        Intent i;
        i.name = id();
        expect(":");
        // S.f, or an activity f the placement puts in a service
        i.function = id();
        if (accept(".")) {
            i.service = i.function;
            i.function = id();
        }
        expect("(");
        if (!is(")")) {
            i.data.push_back(number());
            while (accept(",")) i.data.push_back(number());
        }
        expect(")");
        expect(";");
        return i;
    }

    // pathways : 'pathways' '{' pathway* '}' ;
    void pathways(Specification& s) {
        expect("pathways");
        expect("{");
        while (!is("}")) {
            const std::size_t b = peek().begin;
            s.pathways.push_back(pathway());
            note("pathway", s.pathways.back().to_string(), b);
        }
        expect("}");
    }
    // pathway : 'require' endpoint '->' endpoint ';' | 'forbid' endpoint '->' endpoint ';' | 'disable' ID ';'
    //         | 'leadsto' endpoint '->' endpoint ';' ;
    Pathway pathway() {
        Pathway w;
        if (accept("disable")) {
            w.kind = Pathway::Kind::disable;
            w.to = id();
        } else {
            if (accept("require")) w.kind = Pathway::Kind::require;
            else if (accept("forbid")) w.kind = Pathway::Kind::forbid;
            else if (accept("leadsto")) w.kind = Pathway::Kind::leadsto;
            else fail("expected 'require', 'forbid', 'disable', 'leadsto' or '}'");
            w.from = endpoint();
            expect("->");
            w.to = endpoint();
        }
        expect(";");
        return w;
    }
    // endpoint : ID ('.' ID)? ;
    std::string endpoint() {
        std::string e = id();
        if (accept(".")) e += "." + id();
        return e;
    }

    // equations : 'equations' ID '{' equation+ '}' ;   equation : ('mu' | 'nu') ID '=' hml ';' ;
    void equations(Specification& s) {
        expect("equations");
        id();
        expect("{");
        do {
            Equation e;
            const std::size_t b = peek().begin;
            e.line = peek().line;
            if (accept("mu")) e.least = true;
            else if (accept("nu")) e.least = false;
            else fail("expected 'mu' or 'nu'");
            e.name = id();
            expect("=");
            e.body = hml();
            expect(";");
            note("equation", e.name, b);
            s.equations.push_back(std::move(e));
        } while (!is("}"));
        expect("}");
    }
    // generate : 'generate' ID 'traces' NUMBER 'length' '[' NUMBER ',' NUMBER ']' ';' ;
    Generate generate() {
        expect("generate");
        Generate g;
        g.source = id();
        expect("traces");
        g.traces = natural();
        expect("length");
        expect("[");
        g.min_length = natural();
        expect(",");
        g.max_length = natural();
        expect("]");
        expect(";");
        if (g.min_length > g.max_length) fail("the shortest length exceeds the longest");
        return g;
    }
    std::size_t natural() {
        if (peek().kind != Token::Kind::number || peek().text.find('.') != std::string::npos) fail("expected a natural number");
        return std::stoul(toks_[p_++].text);
    }
    // tbox : 'tbox' ('bound' NUMBER)? '{' axiom* '}' ;
    void tbox(Specification& s) {
        expect("tbox");
        if (accept("bound")) s.tbox_bound = natural();
        if (s.tbox_bound == 0 || s.tbox_bound > 12) fail("a bound between 1 and 12");
        expect("{");
        while (!is("}")) axioms(s.tbox);
        expect("}");
    }
    // axiom : concept 'sub' concept ';' | concept 'equiv' concept ';' | 'disjoint' concept (',' concept)+ ';'
    //       | 'functional' role ';' | 'irreflexive' role ';' | 'disjointroles' role ',' role ';'
    //       | role ('then' role)* 'subrole' role ';' | 'key' STRING '(' role (',' role)* ')' ';'
    //       | 'entails' concept 'sub' concept ';' | 'witness' concept ';' ;
    Axiom axiom() {
        Axiom a;
        a.line = peek().line;
        if (accept("disjoint")) {
            a.kind = Axiom::Kind::disjoint;
            a.concepts.push_back(dl_concept());
            do a.concepts.push_back((expect(","), dl_concept()));
            while (is(","));
        } else if (accept("functional")) {
            a.kind = Axiom::Kind::functional;
            a.roles.push_back(dl_role());
        } else if (accept("irreflexive")) {
            a.kind = Axiom::Kind::irreflexive;
            a.roles.push_back(dl_role());
        } else if (accept("disjointroles")) {
            a.kind = Axiom::Kind::disjoint_roles;
            a.roles.push_back(dl_role());
            expect(",");
            a.roles.push_back(dl_role());
        } else if (accept("key")) {
            a.kind = Axiom::Kind::key;
            DLConcept c;
            c.kind = DLConcept::Kind::name;
            c.name = string();
            a.concepts.push_back(c);
            expect("(");
            a.roles.push_back(dl_role());
            while (accept(",")) a.roles.push_back(dl_role());
            expect(")");
        } else if (accept("entails")) {
            a.kind = Axiom::Kind::entails;
            a.concepts.push_back(dl_concept());
            expect("sub");
            a.concepts.push_back(dl_concept());
        } else if (accept("witness")) {
            a.kind = Axiom::Kind::model;
            a.concepts.push_back(dl_concept());
        } else if ((peek().kind == Token::Kind::string && (is("then", 1) || is("subrole", 1))) || is("inverse")) {
            a.kind = Axiom::Kind::role_inclusion;
            a.roles.push_back(dl_role());
            while (accept("then")) a.roles.push_back(dl_role());
            expect("subrole");
            a.roles.push_back(dl_role());
        } else {
            a.concepts.push_back(dl_concept());
            if (accept("sub")) a.kind = Axiom::Kind::sub;
            else if (accept("equiv")) a.kind = Axiom::Kind::equiv;
            else fail("expected 'sub' or 'equiv'");
            a.concepts.push_back(dl_concept());
        }
        expect(";");
        return a;
    }
    // A name in the schema forms: an identifier or a string.
    std::string schema_name() {
        if (peek().kind == Token::Kind::string) return string();
        if (peek().kind != Token::Kind::id) fail("expected a name");
        return toks_[p_++].text;
    }
    /// The schema forms, lowered to axioms, else one axiom:
    ///   type T ( extends P )? ( '{' field* '}' | ';' )
    ///   field : name ':' type ( '[' n '..' ( m | '*' ) ']' )? ( '@key' | '@unique' )* ';'
    ///   disjoint type T, U, … ;
    /// A field is typed (T sub only field . type); [n..m] bounds how many values it has (atleast n,
    /// atmost m; exactly n when n = m); @unique: no two T share a value (functional inverse field);
    /// @key: T's instances are identified by their key fields (key T (fields)).
    void axioms(std::vector<Axiom>& out) {
        const int line = peek().line;
        auto named = [](const std::string& n) {
            DLConcept c;
            c.kind = DLConcept::Kind::name;
            c.name = n;
            return c;
        };
        auto sub = [&](const std::string& t, DLConcept c, int l) {
            Axiom a;
            a.line = l;
            a.kind = Axiom::Kind::sub;
            a.concepts = {named(t), std::move(c)};
            out.push_back(std::move(a));
        };
        if (accept("type")) {
            const std::string t = schema_name();
            if (accept("extends")) sub(t, named(schema_name()), line);
            if (accept(";")) return;
            expect("{");
            std::vector<DLRole> keys;
            while (!accept("}")) {
                const int fl = peek().line;
                const DLRole r{schema_name(), false};
                expect(":");
                DLConcept filler;
                if (peek().kind == Token::Kind::id && onto::native_type(peek().text)) {
                    filler.kind = DLConcept::Kind::datatype;
                    filler.type = native_type();
                } else {
                    filler = named(schema_name());
                }
                std::optional<std::size_t> lo, hi;
                if (accept("[")) {
                    lo = natural();
                    expect(".");
                    expect(".");
                    if (!accept("*")) hi = natural();
                    expect("]");
                    if (hi && *hi < *lo) fail("the most values are fewer than the fewest");
                }
                bool key = false, unique = false;
                while (accept("@")) {
                    if (peek().kind != Token::Kind::id) fail("expected @key or @unique");
                    const std::string w = toks_[p_++].text;
                    if (w == "key") key = true;
                    else if (w == "unique") unique = true;
                    else fail("expected @key or @unique");
                }
                expect(";");
                DLConcept only;
                only.kind = DLConcept::Kind::only;
                only.role = r;
                only.kids.push_back(filler);
                sub(t, only, fl);
                auto count = [&](DLConcept::Kind k, std::size_t n) {
                    DLConcept c;
                    c.kind = k;
                    c.n = n;
                    c.role = r;
                    c.kids.push_back(filler);
                    sub(t, c, fl);
                };
                if (lo && hi && *lo == *hi) count(DLConcept::Kind::exactly, *lo);
                else {
                    if (lo && *lo > 0) count(DLConcept::Kind::atleast, *lo);
                    if (hi) count(DLConcept::Kind::atmost, *hi);
                }
                if (unique) {
                    Axiom a;
                    a.line = fl;
                    a.kind = Axiom::Kind::functional;
                    a.roles.push_back(DLRole{r.name, true});
                    out.push_back(std::move(a));
                }
                if (key) keys.push_back(r);
            }
            if (!keys.empty()) {
                Axiom a;
                a.line = line;
                a.kind = Axiom::Kind::key;
                a.concepts.push_back(named(t));
                a.roles = keys;
                out.push_back(std::move(a));
            }
            return;
        }
        if (is("disjoint") && is("type", 1)) {
            accept("disjoint");
            accept("type");
            Axiom a;
            a.line = line;
            a.kind = Axiom::Kind::disjoint;
            a.concepts.push_back(named(schema_name()));
            do a.concepts.push_back((expect(","), named(schema_name())));
            while (is(","));
            expect(";");
            out.push_back(std::move(a));
            return;
        }
        out.push_back(axiom());
    }
    // role : 'inverse'? STRING ;
    DLRole dl_role() {
        DLRole r;
        r.inverse = accept("inverse");
        r.name = peek().kind == Token::Kind::string ? string() : id();
        return r;
    }
    // concept : conceptAnd ('or' conceptAnd)* ;  conceptAnd : conceptAtom ('and' conceptAtom)* ;
    DLConcept dl_concept() {
        DLConcept c = dl_and();
        if (!is("or")) return c;
        DLConcept d;
        d.kind = DLConcept::Kind::disjunction;
        d.kids.push_back(c);
        while (accept("or")) d.kids.push_back(dl_and());
        return d;
    }
    DLConcept dl_and() {
        DLConcept c = dl_atom();
        if (!is("and")) return c;
        DLConcept d;
        d.kind = DLConcept::Kind::conjunction;
        d.kids.push_back(c);
        while (accept("and")) d.kids.push_back(dl_atom());
        return d;
    }
    // conceptAtom : 'top' | 'bottom' | STRING | nativeType | 'not' conceptAtom
    //             | ('some' | 'only') role '.' conceptAtom
    //             | ('atleast' | 'atmost' | 'exactly') NUMBER role ('.' conceptAtom)?
    //             | '{' literal (',' literal)* '}' | '(' concept ')' ;
    DLConcept dl_atom() {
        DLConcept c;
        if (accept("top")) c.kind = DLConcept::Kind::top;
        else if (accept("bottom")) c.kind = DLConcept::Kind::bottom;
        else if (peek().kind == Token::Kind::string) {
            c.kind = DLConcept::Kind::name;
            c.name = string();
        } else if (accept("not")) {
            c.kind = DLConcept::Kind::negation;
            c.kids.push_back(dl_atom());
        } else if (is("some") || is("only")) {
            c.kind = accept("some") ? DLConcept::Kind::some : (expect("only"), DLConcept::Kind::only);
            c.role = dl_role();
            expect(".");
            c.kids.push_back(dl_atom());
        } else if (is("atleast") || is("atmost") || is("exactly")) {
            c.kind = accept("atleast") ? DLConcept::Kind::atleast : accept("atmost") ? DLConcept::Kind::atmost : (expect("exactly"), DLConcept::Kind::exactly);
            c.n = natural();
            c.role = dl_role();
            if (accept(".")) c.kids.push_back(dl_atom());
        } else if (accept("{")) {
            c.kind = DLConcept::Kind::values;
            do {
                DLLiteral l;
                if (peek().kind == Token::Kind::string) {
                    l.text = string();
                } else {
                    const bool neg = accept("-");
                    if (peek().kind != Token::Kind::number) fail("expected a literal");
                    l.text = (neg ? "-" : "") + toks_[p_++].text;
                    l.number = true;
                }
                c.values.push_back(l);
            } while (accept(","));
            expect("}");
        } else if (accept("(")) {
            c = dl_concept();
            expect(")");
        } else if (peek().kind == Token::Kind::id && onto::native_type(peek().text)) {
            c.kind = DLConcept::Kind::datatype;
            c.type = native_type();
        } else if (is_id()) {  // a concept named without quotes
            c.kind = DLConcept::Kind::name;
            c.name = id();
        } else {
            fail("expected a concept");
        }
        return c;
    }

    // act : actionSpec ('where' '{' condition '}')? ;
    DeclareAct act() {
        DeclareAct a{action_spec(), std::nullopt};
        if (accept("where")) {
            expect("{");
            a.where = condition();
            expect("}");
        }
        return a;
    }

    // property : 'property' ID ':' ('deadlockfree' | hml) ';' ;
    Property property() {
        expect("property");
        Property p;
        p.name = id();
        expect(":");
        if (accept("deadlockfree")) p.deadlockfree = true;
        else p.formula = hml();
        expect(";");
        return p;
    }
    // hml : hmlAnd ('or' hmlAnd)* ;
    Hml hml() {
        Hml h = hml_and();
        if (!is("or")) return h;
        Hml d{Hml::Kind::disjunction, false, {}, {h}};
        while (accept("or")) d.kids.push_back(hml_and());
        return d;
    }
    // hmlAnd : hmlAtom ('and' hmlAtom)* ;
    Hml hml_and() {
        Hml h = hml_atom();
        if (!is("and")) return h;
        Hml d{Hml::Kind::conjunction, false, {}, {h}};
        while (accept("and")) d.kids.push_back(hml_atom());
        return d;
    }
    // hmlAtom : 'tt' | 'ff' | '<' actions '>' hmlAtom | '<->' hmlAtom | '[' actions ']' hmlAtom
    //         | ('always' | 'possibly' | 'eventually') hmlAtom | '{' condition '}' | '(' hml ')' ;
    Hml hml_atom() {
        if (accept("tt")) return Hml{Hml::Kind::tt, false, {}, {}};
        if (accept("{")) {
            Hml h{Hml::Kind::data, false, {}, {}, {}};
            h.data = condition();
            expect("}");
            return h;
        }
        if (accept("always")) return Hml{Hml::Kind::always, false, {}, {hml_atom()}};
        if (accept("possibly")) return Hml{Hml::Kind::possibly, false, {}, {hml_atom()}};
        if (accept("eventually")) return Hml{Hml::Kind::eventually, false, {}, {hml_atom()}};
        if (accept("<->")) return Hml{Hml::Kind::diamond, true, {}, {hml_atom()}};
        // never a step (where c): always [a] { not c }, or always [a] ff; never { c }: always { not c }
        if (accept("never")) {
            Hml inner;
            if (accept("{")) {
                inner = Hml{Hml::Kind::data, false, {}, {}, {}};
                inner.data = Cond{Cond::Kind::negation, "", {}, {}, {condition()}};
                expect("}");
            } else {
                DeclareAct a = act();
                Hml k{Hml::Kind::ff, false, {}, {}, {}};
                if (a.where) {
                    k = Hml{Hml::Kind::data, false, {}, {}, {}};
                    k.data = Cond{Cond::Kind::negation, "", {}, {}, {*a.where}};
                }
                inner = Hml{Hml::Kind::box, false, {a.action}, {k}, {}};
                inner.written = "never " + a.to_string();
            }
            Hml out{Hml::Kind::always, false, {}, {inner}, {}};
            out.written = inner.kind == Hml::Kind::data ? "never { " + spec::to_string(inner.data.kids[0]) + " }" : inner.written;
            inner.written.clear();
            out.kids[0].written.clear();
            return out;
        }
        // within_steps(N, φ): on every path, φ within N steps (φ ∨ (<->tt ∧ [-](φ ∨ …)), N times)
        if (is("within_steps") && is("(", 1)) {
            const Token& t = peek();
            accept("within_steps");
            expect("(");
            const std::size_t n = natural();
            if (n > 256) throw ParseError(t.line, t.column, "within_steps takes at most 256 steps");
            expect(",");
            const Hml goal = hml();
            expect(")");
            Hml w = goal;
            for (std::size_t i = 0; i < n; ++i) {
                Hml step{Hml::Kind::conjunction, false, {},
                         {Hml{Hml::Kind::diamond, true, {}, {Hml{Hml::Kind::tt, false, {}, {}, {}}}, {}},
                          Hml{Hml::Kind::box, true, {}, {w}, {}}},
                         {}};
                w = Hml{Hml::Kind::disjunction, false, {}, {goal, step}, {}};
            }
            w.written = "within_steps(" + std::to_string(n) + ", " + goal.to_string() + ")";
            return w;
        }
        // a Declare clause: ID '(' act (',' act)* (',' NUMBER)? ')'
        if (is_id() && is("(", 1)) {
            const Token& t = peek();
            if (!templates.contains(t.text) && !template_aliases.contains(t.text)) fail("unknown Declare template");
            Hml h{Hml::Kind::declare, false, {}, {}, {}};
            h.name = id();
            std::string alias;
            if (auto it = template_aliases.find(h.name); it != template_aliases.end()) {
                alias = h.name;
                h.name = it->second;
            }
            expect("(");
            h.args.push_back(act());
            while (accept(",")) {
                if (peek().kind == Token::Kind::number) {
                    h.count = natural();
                    break;
                }
                h.args.push_back(act());
            }
            expect(")");
            const std::size_t want = unary_templates.contains(h.name) ? 1 : 2;
            if (h.args.size() != want)
                throw ParseError(t.line, t.column, h.name + " takes " + std::to_string(want) + " activit" + (want == 1 ? "y" : "ies"));
            if (h.count && h.name != "Existence" && h.name != "Absence" && h.name != "Exactly")
                throw ParseError(t.line, t.column, h.name + " takes no count");
            if (h.count && *h.count == 0) throw ParseError(t.line, t.column, "a count is at least 1");
            if (!alias.empty()) {
                std::string args;
                for (const auto& x : h.args) args += (args.empty() ? "" : ", ") + x.to_string();
                h.written = alias + "(" + args + ")";
            }
            return h;
        }
        // a variable of an equations block
        if (is_id()) {
            Hml h{Hml::Kind::var, false, {}, {}, {}};
            h.name = id();
            return h;
        }
        if (accept("ff")) return Hml{Hml::Kind::ff, false, {}, {}};
        if (accept("(")) {
            Hml h = hml();
            expect(")");
            return h;
        }
        Hml h;
        std::string close;
        if (accept("<")) {
            h.kind = Hml::Kind::diamond;
            close = ">";
        } else if (accept("[")) {
            h.kind = Hml::Kind::box;
            close = "]";
        } else {
            fail("expected 'tt', 'ff', '<', '[', '(', '{', a modality, a Declare clause or a variable");
        }
        // actions : '-' | actionSpec (',' actionSpec)* ;
        if (accept("-")) {
            h.any = true;
        } else {
            do h.actions.push_back(action_spec());
            while (accept(","));
        }
        expect(close);
        h.kids.push_back(hml_atom());
        return h;
    }
    // actionSpec : 'event' STRING | 'call' endpoint | 'return' endpoint | 'link' endpoint '->' endpoint | 'action' STRING ;
    ActionSpec action_spec() {
        ActionSpec a;
        if (accept("event")) {
            a.kind = ActionSpec::Kind::event;
            a.text = string();
        } else if (accept("action")) {
            a.kind = ActionSpec::Kind::action;
            a.text = string();
        } else if (accept("call")) {
            a.kind = ActionSpec::Kind::call;
            a.text = endpoint();
        } else if (accept("return")) {
            a.kind = ActionSpec::Kind::ret;
            a.text = endpoint();
        } else if (accept("together")) {
            // 'together' '(' actionSpec (',' actionSpec)+ ')': a polyadic step with a constituent of each
            a.kind = ActionSpec::Kind::together;
            expect("(");
            a.parts.push_back(action_spec());
            do {
                expect(",");
                a.parts.push_back(action_spec());
            } while (is(","));
            expect(")");
        } else if (accept("link")) {
            a.kind = ActionSpec::Kind::link;
            a.text = endpoint();
            expect("->");
            a.to = endpoint();
        } else {
            fail("expected 'event', 'call', 'return', 'link', 'together' or 'action'");
        }
        return a;
    }
};

}  // namespace

/// The constructors of the data types, once all are declared: T.C(…) (parsed as a call) and
/// T.C (parsed as a name) are constructions
void resolve_data(Specification& s) {
    std::map<std::string, std::size_t> arity;
    for (const auto& t : s.types)
        for (const auto& c : t.ctors) arity[t.name + "." + c.name] = c.payload.size();
    // T.C with T a declared tagged union and C none of its constructors: refused where written
    auto unknown = [&](const std::string& tag, int line) {
        const auto dot = tag.find('.');
        if (dot == std::string::npos) return;
        for (const auto& t : s.types) {
            if (t.name != tag.substr(0, dot) || t.ctors.empty()) continue;
            std::string known;
            for (const auto& c : t.ctors) known += (known.empty() ? "" : ", ") + c.name;
            throw ParseError(line, 1, t.name + " has no constructor " + tag.substr(dot + 1) + " (its constructors: " + known + ")");
        }
    };
    std::function<void(Expr&)> ex = [&](Expr& e) {
        for (auto& k : e.kids) ex(k);
        // e is T.C, a match's arm: a constructor of T
        if (e.kind == Expr::Kind::apply && e.ext && e.ext->builtin == mdf::Extern::Builtin::test && !arity.contains(e.ext->tag)) unknown(e.ext->tag, e.line);
        if (e.kind == Expr::Kind::apply && !e.ext) {
            if (arity.find(e.target.name) == arity.end()) unknown(e.target.name, e.line);
            if (auto it = arity.find(e.target.name); it != arity.end()) {
                if (it->second != e.kids.size())
                    throw ParseError(e.line, 1, e.target.name + " takes " + std::to_string(it->second) + " field(s), given " + std::to_string(e.kids.size()));
                e.ext = mdf::data::construct(e.target.name, e.kids.size());
            }
        } else if (e.kind == Expr::Kind::target && e.target.path.size() == 2) {
            const std::string tag = e.target.path[0] + "." + e.target.path[1];
            if (arity.find(tag) == arity.end()) unknown(tag, e.line);
            if (auto it = arity.find(tag); it != arity.end()) {
                if (it->second != 0) throw ParseError(e.line, 1, tag + " takes " + std::to_string(it->second) + " field(s): write " + tag + "(…)");
                Expr c;
                c.kind = Expr::Kind::apply;
                c.ext = mdf::data::construct(tag, 0);
                c.target.name = tag;
                c.target.path = {tag};
                c.line = e.line;
                e = c;
            }
        }
    };
    std::function<void(Cond&)> cx = [&](Cond& c) {
        for (auto& e : c.sides) ex(e);
        for (auto& k : c.kids) cx(k);
    };
    std::function<void(std::vector<Statement>&)> sx = [&](std::vector<Statement>& ss) {
        for (auto& st : ss) {
            ex(st.value);
            cx(st.cond);
            if (st.invocation) {
                for (auto& a : st.invocation->args) ex(a);
                for (auto& [n, a] : st.invocation->named) ex(a);
            }
            sx(st.body);
            sx(st.otherwise);
        }
    };
    std::function<void(Hml&)> hx = [&](Hml& h) {
        if (h.kind == Hml::Kind::data) cx(h.data);
        for (auto& d : h.args)
            if (d.where) cx(*d.where);
        for (auto& k : h.kids) hx(k);
    };
    for (auto& sv : s.services)
        for (auto& f : sv.functions) sx(f.body);
    for (auto& p : s.properties)
        if (!p.deadlockfree) hx(p.formula);
    for (auto& e : s.equations) hx(e.body);

    // arithmetic on a structured value: refused where it is written (not a number)
    for (const auto& sv : s.services)
        for (const auto& f : sv.functions) {
            std::map<std::string, std::string> typed;  // the names of data values in scope ↦ their type
            for (const auto& l : s.locations)
                if (l.name == sv.location)
                    for (const auto& v : l.variables)
                        if (!v.datatype.empty()) typed[v.name] = v.datatype;
            for (const auto& [n, t] : sv.local_datatypes)
                if (t != "any") typed[n] = t;  // (a match's field: its type unknown here)
            for (const auto& [n, t] : sv.locals)
                if (!sv.local_datatypes.contains(n)) typed.erase(n);
            for (const auto& p : f.params) {
                if (!p.datatype.empty()) typed[p.name] = p.datatype;
                else typed.erase(p.name);
            }
            auto type_of = [&](const Expr& e) -> std::string {
                if (e.kind == Expr::Kind::target && e.target.path.size() <= 1)
                    if (auto it = typed.find(e.target.name); it != typed.end()) return it->second;
                if (e.kind == Expr::Kind::apply && e.ext && e.ext->builtin == mdf::Extern::Builtin::construct)
                    return e.ext->tag.empty() ? std::string("a tuple") : e.ext->tag.substr(0, e.ext->tag.find('.'));
                return "";
            };
            std::function<void(const Expr&)> ax = [&](const Expr& e) {
                if (e.kind == Expr::Kind::binary || e.kind == Expr::Kind::neg)
                    for (const auto& k : e.kids)
                        if (const std::string t = type_of(k); !t.empty())
                            throw ParseError(e.line ? e.line : k.line, 1,
                                             "arithmetic on " + to_string(k) + ", a value of the data type " + t + " (not a number: match on it, or project a field)");
                for (const auto& k : e.kids) ax(k);
            };
            std::function<void(const Cond&)> acx = [&](const Cond& c) {
                for (const auto& e : c.sides) ax(e);
                for (const auto& k : c.kids) acx(k);
            };
            std::function<void(const std::vector<Statement>&)> asx = [&](const std::vector<Statement>& ss) {
                for (const auto& st : ss) {
                    ax(st.value);
                    acx(st.cond);
                    if (st.invocation) {
                        for (const auto& a : st.invocation->args) ax(a);
                        for (const auto& [n, a] : st.invocation->named) ax(a);
                    }
                    asx(st.body);
                    asx(st.otherwise);
                }
            };
            asx(f.body);
        }
}


void infer_ontologies(Specification& s) {
    for (auto& sv : s.services) {
        if (sv.ontology) continue;
        // the structured names: records (name ↦ concept), concept parameters ((function, name) ↦ concept)
        std::map<std::string, std::string> records(sv.records.begin(), sv.records.end());
        std::map<std::pair<std::string, std::string>, std::string> params;
        for (const auto& f : sv.functions)
            for (const auto& p : f.params)
                if (p.concept_name) params[{f.name, p.name}] = *p.concept_name;
        if (records.empty() && params.empty()) continue;
        std::map<std::string, std::vector<std::string>> fields;  // concept ↦ its fields, in order of use
        for (const auto& [r, c] : records) fields[c];
        for (const auto& [k, c] : params) fields[c];
        auto field = [&](const std::string& c, const std::string& f) {
            auto& v = fields[c];
            if (std::find(v.begin(), v.end(), f) == v.end()) v.push_back(f);
        };
        // in the code: r.F, p.F (a parameter shadows a record)
        for (const auto& f : sv.functions) {
            auto concept_of = [&](const std::string& n) -> const std::string* {
                if (auto it = params.find({f.name, n}); it != params.end()) return &it->second;
                for (const auto& p : f.params)
                    if (p.name == n) return nullptr;
                if (auto it = records.find(n); it != records.end()) return &it->second;
                return nullptr;
            };
            auto target = [&](const Target& t) {
                if (t.path.size() >= 2)
                    if (const std::string* c = concept_of(t.path[0])) field(*c, t.path[1]);
            };
            std::function<void(const Expr&)> ex = [&](const Expr& e) {
                if (e.kind == Expr::Kind::target) target(e.target);
                for (const auto& k : e.kids) ex(k);
            };
            std::function<void(const Cond&)> cx = [&](const Cond& c) {
                for (const auto& e : c.sides) ex(e);
                for (const auto& k : c.kids) cx(k);
            };
            std::function<void(const std::vector<Statement>&)> sx = [&](const std::vector<Statement>& ss) {
                for (const auto& st : ss) {
                    if (st.target) target(*st.target);
                    ex(st.value);
                    cx(st.cond);
                    if (st.invocation) {
                        for (const auto& a : st.invocation->args) ex(a);
                        for (const auto& [n, a] : st.invocation->named) ex(a);
                    }
                    sx(st.body);
                    sx(st.otherwise);
                }
            };
            sx(f.body);
        }
        // in the rules: S.r.F, S.f.p.F
        std::function<void(const Expr&)> rx = [&](const Expr& e) {
            const auto& p = e.target.path;
            if (e.kind == Expr::Kind::target && p.size() >= 3 && p[0] == sv.name) {
                if (auto it = records.find(p[1]); it != records.end()) field(it->second, p[2]);
                else if (p.size() >= 4)
                    if (auto jt = params.find({p[1], p[2]}); jt != params.end()) field(jt->second, p[3]);
            }
            for (const auto& k : e.kids) rx(k);
        };
        std::function<void(const Cond&)> rcx = [&](const Cond& c) {
            for (const auto& e : c.sides) rx(e);
            for (const auto& k : c.kids) rcx(k);
        };
        std::function<void(const Hml&)> hx = [&](const Hml& h) {
            if (h.kind == Hml::Kind::data) rcx(h.data);
            for (const auto& d : h.args)
                if (d.where) rcx(*d.where);
            for (const auto& k : h.kids) hx(k);
        };
        for (const auto& p : s.properties)
            if (!p.deadlockfree) hx(p.formula);
        for (const auto& e : s.equations) hx(e.body);
        // the ontology, named after the service (another name if that one is taken)
        std::string name = sv.name;
        while (std::any_of(s.ontologies.begin(), s.ontologies.end(), [&](const OntologyDecl& o) { return o.name == name; })) name += "_";
        OntologyDecl o;
        o.name = name;
        o.inferred = true;
        std::string text = "\"" + name + "\" {\n";
        for (const auto& [c, fs] : fields) {
            text += "  concept \"" + c + "\" {";
            for (const auto& f : fs) text += " \"" + f + "\": INTEGER";
            text += " }\n";
        }
        o.text = text + "}";
        o.written = o.text;
        s.ontologies.push_back(o);
        sv.ontology = name;
    }
}

Specification parse(const std::string& text) { return Parser(text).specification(); }

// ---------------------------------------------------------------- @inject

namespace {
namespace fs = std::filesystem;

std::string canonical_path(const std::string& p) {
    std::error_code ec;
    const auto c = fs::weakly_canonical(fs::absolute(p, ec), ec);
    return ec ? p : c.string();
}

std::optional<std::string> read_disk(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return std::nullopt;
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

struct Expander {
    FileReader read;
    bool tolerant;
    Source& out;
    std::vector<std::string> stack;  // the files being expanded

    /// Expand `text` (of `file`) at the end of out.text; `node` collects its injections.
    void run(const std::string& text, const std::string& file, Injection& node) {
        std::size_t seg = 0;  // start of the current run of this file's text
        auto flush = [&](std::size_t upto) {
            if (upto > seg) {
                out.segments.push_back(SourceSegment{out.text.size(), out.text.size() + (upto - seg), file, seg});
                out.text.append(text, seg, upto - seg);
            }
        };
        int line = 1, col = 1;
        auto step = [&](std::size_t& i) {
            if (text[i] == '\n') {
                ++line;
                col = 1;
            } else {
                ++col;
            }
            ++i;
        };
        std::size_t i = 0;
        while (i < text.size()) {
            if (text.compare(i, 2, "//") == 0) {
                while (i < text.size() && text[i] != '\n') step(i);
                continue;
            }
            if (text.compare(i, 2, "/*") == 0) {
                const auto e = text.find("*/", i + 2);
                const std::size_t stop = e == std::string::npos ? text.size() : e + 2;
                while (i < stop) step(i);
                continue;
            }
            if (text[i] == '"') {
                step(i);
                while (i < text.size() && text[i] != '"') {
                    if (text[i] == '\\' && i + 1 < text.size()) step(i);
                    step(i);
                }
                if (i < text.size()) step(i);
                continue;
            }
            if (text.compare(i, 7, "@inject") != 0) {
                step(i);
                continue;
            }
            // @inject "path" ;?
            const std::size_t begin = i;
            const int dl = line, dc = col;
            std::size_t j = i + 7;
            while (j < text.size() && (text[j] == ' ' || text[j] == '\t')) ++j;
            if (j >= text.size() || text[j] != '"')
                throw ParseError(dl, dc, "expected a path in double quotes after @inject", std::string::npos, file);
            const auto close = text.find('"', j + 1);
            if (close == std::string::npos || text.find('\n', j + 1) < close)
                throw ParseError(dl, dc, "unterminated path after @inject", std::string::npos, file);
            const std::string written = text.substr(j + 1, close - j - 1);
            std::size_t end = close + 1;
            {
                std::size_t k = end;
                while (k < text.size() && (text[k] == ' ' || text[k] == '\t')) ++k;
                if (k < text.size() && text[k] == ';') end = k + 1;
            }
            const fs::path base = file.empty() ? fs::current_path() : fs::path(file).parent_path();
            const std::string target = canonical_path(fs::path(written).is_absolute() ? written : (base / written).string());
            Injection child;
            child.file = target;
            child.written = written;
            child.from = file;
            child.line = dl;
            child.column = dc;
            child.begin = begin;
            child.end = end;
            flush(begin);
            // the directive itself becomes white space (one blank per character: offsets of what
            // follows stay meaningful within the run), then the file's content
            std::optional<std::string> content;
            if (std::find(stack.begin(), stack.end(), target) != stack.end()) {
                std::string cycle;
                for (auto it = std::find(stack.begin(), stack.end(), target); it != stack.end(); ++it) cycle += fs::path(*it).filename().string() + " -> ";
                child.error = "circular injection: " + cycle + fs::path(target).filename().string();
            } else if (!(content = out.files.contains(target) ? std::optional(out.files.at(target)) : read(target))) {
                child.error = "cannot read " + written + " (" + target + ")";
            }
            if (!child.error.empty() && !tolerant) throw ParseError(dl, dc, child.error, std::string::npos, file);
            if (child.error.empty()) {
                out.files.emplace(target, *content);
                stack.push_back(target);
                out.text += "\n";  // the injected text starts on a line of its own
                out.segments.push_back(SourceSegment{out.text.size() - 1, out.text.size(), file, begin});
                if (fs::path(target).extension() == ".christine") {
                    // a Christine module: christine { its text }, checked by Christine before anything
                    // else (spec/christine.hpp); its text kept as it is (no injections inside)
                    const std::size_t open = out.text.size();
                    out.text += "christine {\n";
                    out.segments.push_back(SourceSegment{open, out.text.size(), file, begin});
                    out.segments.push_back(SourceSegment{out.text.size(), out.text.size() + content->size(), target, 0});
                    out.text += *content;
                    const std::size_t close = out.text.size();
                    out.text += "\n}";
                    out.segments.push_back(SourceSegment{close, out.text.size(), file, end});
                } else {
                    run(*content, target, child);
                }
                out.text += "\n";
                out.segments.push_back(SourceSegment{out.text.size() - 1, out.text.size(), file, end});
                stack.pop_back();
            }
            node.children.push_back(std::move(child));
            while (i < end) step(i);
            seg = end;
        }
        flush(text.size());
    }
};
}  // namespace

SourcePosition Source::at(std::size_t offset) const {
    SourcePosition p;
    const SourceSegment* s = nullptr;
    for (const auto& x : segments)
        if (x.begin <= offset && offset < x.end) s = &x;
    if (!s && !segments.empty()) s = offset >= segments.back().end ? &segments.back() : &segments.front();
    if (!s) return p;
    p.file = s->file;
    p.offset = s->file_offset + (offset >= s->begin ? std::min(offset, s->end) - s->begin : 0);
    const auto it = files.find(s->file);
    if (it == files.end()) return p;
    const std::string& t = it->second;
    for (std::size_t k = 0; k < p.offset && k < t.size(); ++k) {
        if (t[k] == '\n') {
            ++p.line;
            p.column = 1;
        } else {
            ++p.column;
        }
    }
    return p;
}

Source expand(const std::string& text, const std::string& path, const FileReader& read, bool tolerant) {
    Source out;
    const std::string file = path.empty() ? std::string() : canonical_path(path);
    out.files.emplace(file, text);
    out.root.file = file;
    Expander x{read ? read : FileReader(read_disk), tolerant, out, {file}};
    x.run(text, file, out.root);
    return out;
}

Source expand_file(const std::string& path, const FileReader& read, bool tolerant) {
    const std::string file = canonical_path(path);
    const auto content = read ? read(file) : read_disk(file);
    if (!content) throw std::runtime_error("cannot read " + path);
    return expand(*content, file, read, tolerant);
}

Specification parse(const Source& source) {
    try {
        Specification s = Parser(source.text).specification();
        s.source = std::make_shared<const Source>(source);
        return s;
    } catch (const ParseError& e) {
        if (e.offset == std::string::npos || !e.file.empty()) throw;
        const auto p = source.at(e.offset);
        throw ParseError(p.line, p.column, e.message, p.offset, p.file);
    }
}

Specification parse_file(const std::string& path) { return parse(expand_file(path)); }

std::vector<std::string> keyword_list() { return {keywords.begin(), keywords.end()}; }

}  // namespace spec
