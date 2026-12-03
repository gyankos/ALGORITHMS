// formallogic -- Christine: the lexer and the layout (lib/christine/lexer.ex, layout.ex).
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <map>

#include "christine/christine.hpp"

namespace christine {

namespace {

std::u32string decode(const std::string& s) {
    std::u32string out;
    for (std::size_t i = 0; i < s.size();) {
        const unsigned char c = static_cast<unsigned char>(s[i]);
        char32_t cp;
        int n;
        if (c < 0x80) { cp = c; n = 1; }
        else if ((c >> 5) == 6) { cp = c & 0x1F; n = 2; }
        else if ((c >> 4) == 14) { cp = c & 0x0F; n = 3; }
        else { cp = c & 0x07; n = 4; }
        for (int k = 1; k < n && i + k < s.size(); ++k) cp = (cp << 6) | (static_cast<unsigned char>(s[i + k]) & 0x3F);
        out += cp;
        i += n;
    }
    return out;
}
std::string encode(char32_t cp) {
    std::string o;
    if (cp < 0x80) o += static_cast<char>(cp);
    else if (cp < 0x800) { o += static_cast<char>(0xC0 | (cp >> 6)); o += static_cast<char>(0x80 | (cp & 0x3F)); }
    else if (cp < 0x10000) { o += static_cast<char>(0xE0 | (cp >> 12)); o += static_cast<char>(0x80 | ((cp >> 6) & 0x3F)); o += static_cast<char>(0x80 | (cp & 0x3F)); }
    else { o += static_cast<char>(0xF0 | (cp >> 18)); o += static_cast<char>(0x80 | ((cp >> 12) & 0x3F)); o += static_cast<char>(0x80 | ((cp >> 6) & 0x3F)); o += static_cast<char>(0x80 | (cp & 0x3F)); }
    return o;
}
std::string encode(const std::u32string& s) {
    std::string o;
    for (char32_t c : s) o += encode(c);
    return o;
}

const std::map<std::string, std::string> keywords = {
    {"Module", "module"}, {"Section", "section"}, {"Variable", "variable"}, {"Hypothesis", "hypothesis"},
    {"Definition", "definition"}, {"definition", "definition"}, {"Theorem", "theorem"}, {"theorem", "theorem"},
    {"Axiom", "axiom"}, {"axiom", "axiom"}, {"Parameter", "axiom"}, {"Conjecture", "axiom"}, {"Lemma", "lemma"},
    {"Remark", "remark"}, {"Fact", "fact"}, {"Fixpoint", "fixpoint"}, {"Notation", "notation"}, {"Proof", "proof_kw"},
    {"Qed", "qed"}, {"Inductive", "inductive_kw"}, {"forall", "forall"}, {"exists", "exists"}, {"fun", "fun_kw"},
    {"match", "match_kw"}, {"with", "with_kw"}, {"end", "end_kw"}, {"Type", "type_kw"}, {"Set", "type_kw"},
    {"Prop", "prop_kw"}, {"import", "import"}, {"Require", "require"}, {"Import", "import_kw"}, {"Check", "check_kw"},
    {"Print", "print_kw"}, {"Eval", "eval_kw"}, {"Search", "search_kw"}, {"let", "let"}, {"in", "in"},
    {"if", "if_kw"}, {"then", "then_kw"}, {"else", "else_kw"}};

bool op_char(char32_t c) {
    static const std::u32string ops = U"=|:<>+-*/%^&!$#@?\\~";
    return ops.find(c) != std::u32string::npos;
}
bool ident_start(char32_t c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
bool ident_char(char32_t c) { return ident_start(c) || (c >= '0' && c <= '9') || c == '\''; }

}  // namespace

std::variant<std::vector<Token>, std::string> lex(const std::string& source) {
    std::u32string s = decode(source);
    for (auto& c : s) {
        if (c == 0x2019) c = '\'';
        else if (c == 0x2212 || c == 0x2013 || c == 0x2014) c = '-';
        else if (c == 0x02DC || c == 0x02D8) c = '~';
        else if (c == 0x00A0) c = ' ';
    }
    std::vector<Token> out;
    int line = 1, col = 1;
    std::size_t i = 0;
    auto tok = [&](const std::string& kind, int l, int c, std::string text = {}, long long num = 0) {
        out.push_back(Token{kind, l, c, std::move(text), num});
    };
    auto at = [&](std::size_t k) -> char32_t { return k < s.size() ? s[k] : 0; };
    while (i < s.size()) {
        const char32_t c = s[i];
        if (c == '\n') { ++line; col = 1; ++i; continue; }
        if (c == ' ') { ++col; ++i; continue; }
        if (c == '\r') { ++i; continue; }
        if (c == '\t') { col += 4; ++i; continue; }
        if (c == 0x2019) { tok("ident", line, col, "'"); ++col; ++i; continue; }
        if (c == 0x02DC) { tok("operator", line, col, "~"); ++col; ++i; continue; }
        if (c == 0x2212 || c == 0x2013 || c == 0x2014) { tok("operator", line, col, "-"); ++col; ++i; continue; }
        if (c == '(' && at(i + 1) == '*') {
            i += 2;
            col += 2;
            int depth = 1;
            while (depth > 0 && i < s.size()) {
                if (s[i] == '(' && at(i + 1) == '*') { ++depth; i += 2; col += 2; }
                else if (s[i] == '*' && at(i + 1) == ')') { --depth; i += 2; col += 2; }
                else if (s[i] == '\n') { ++line; col = 1; ++i; }
                else { ++col; ++i; }
            }
            continue;
        }
        if (c == '-' && at(i + 1) == '-') {
            while (i < s.size() && s[i] != '\n') ++i;
            continue;
        }
        if (c == '(') { tok("left_paren", line, col); ++col; ++i; continue; }
        if (c == ')') { tok("right_paren", line, col); ++col; ++i; continue; }
        if (c == '[') { tok("left_square", line, col); ++col; ++i; continue; }
        if (c == ']') { tok("right_square", line, col); ++col; ++i; continue; }
        if (c == '{') { tok("left_brace", line, col); ++col; ++i; continue; }
        if (c == '}') { tok("right_brace", line, col); ++col; ++i; continue; }
        if (c == ',') { tok("comma", line, col); ++col; ++i; continue; }
        if (c == ';') { tok("semicolon", line, col); ++col; ++i; continue; }
        if (c == '.' && at(i + 1) == '.') { tok("operator", line, col, ".."); col += 2; i += 2; continue; }
        if (c == '.') { tok("dot", line, col); ++col; ++i; continue; }
        if (c >= '0' && c <= '9') {
            std::size_t j = i;
            long long v = 0;
            while (j < s.size() && s[j] >= '0' && s[j] <= '9') v = v * 10 + (s[j++] - '0');
            tok("number", line, col, {}, v);
            col += static_cast<int>(j - i);
            i = j;
            continue;
        }
        if (ident_start(c)) {
            std::size_t j = i;
            while (j < s.size() && ident_char(s[j])) ++j;
            const std::string id = encode(s.substr(i, j - i));
            auto kw = keywords.find(id);
            if (kw != keywords.end()) tok(kw->second, line, col);
            else tok("ident", line, col, id);
            col += static_cast<int>(j - i);
            i = j;
            continue;
        }
        if (c == '-' && at(i + 1) == '>') { tok("arrow", line, col); col += 2; i += 2; continue; }
        if (c == 0x2212 && at(i + 1) == '>') { tok("arrow", line, col); col += 2; i += 2; continue; }
        if (c == '-' && at(i + 1) == ' ' && at(i + 2) == '>') { tok("arrow", line, col); col += 3; i += 3; continue; }
        if (c == 0x2212 && at(i + 1) == ' ' && at(i + 2) == '>') { tok("arrow", line, col); col += 3; i += 3; continue; }
        if (op_char(c)) {
            std::size_t j = i;
            while (j < s.size() && op_char(s[j])) ++j;
            const std::string op = encode(s.substr(i, j - i));
            static const std::map<std::string, std::string> named = {{":=", "assign"}, {"=>", "fat_arrow"}, {"|", "pipe"}, {":", "colon"},
                                                                      {"->", "arrow"}, {"<-", "back_arrow"}, {"<->", "iff"}, {"\\/", "or_kw"},
                                                                      {"/\\", "and_kw"}, {"::", "cons"}};
            auto it = named.find(op);
            if (it != named.end()) tok(it->second, line, col);
            else tok("operator", line, col, op);
            col += static_cast<int>(j - i);
            i = j;
            continue;
        }
        if (c == '"') {
            std::size_t j = i + 1;
            std::u32string str;
            while (j < s.size() && s[j] != '"') {
                if (s[j] == '\\' && j + 1 < s.size()) {
                    str += s[j];
                    str += s[j + 1];
                    j += 2;
                } else {
                    str += s[j++];
                }
            }
            tok("string", line, col, encode(str));
            col += static_cast<int>(str.size()) + 2;
            i = j < s.size() ? j + 1 : j;
            continue;
        }
        return "Unexpected character: " + encode(c) + " at " + std::to_string(line) + ":" + std::to_string(col);
    }
    return out;
}

std::vector<Token> layout(const std::vector<Token>& tokens) {
    std::vector<int> blocks{1};
    int prev_line = -1;
    bool wait = false;
    std::vector<Token> acc;
    static const std::vector<std::string> closing = {"right_paren", "right_square", "right_brace", "v_right_brace"};
    static const std::vector<std::string> openers = {"where", "of", "let", "inductive_kw", "definition", "theorem", "module", "assign"};
    for (const Token& t : tokens) {
        const bool new_line = prev_line != -1 && t.line > prev_line;
        if (wait && std::find(closing.begin(), closing.end(), t.kind) == closing.end()) {
            blocks.insert(blocks.begin(), t.col);
            acc.push_back(Token{"v_left_brace", t.line, t.col, {}, 0});
        }
        if (new_line) {
            while (!blocks.empty()) {
                const int b = blocks.front();
                if (t.col == b) {
                    acc.push_back(Token{"v_semicolon", t.line, t.col, {}, 0});
                    break;
                }
                if (t.col < b) {
                    blocks.erase(blocks.begin());
                    acc.push_back(Token{"v_right_brace", t.line, t.col, {}, 0});
                    continue;
                }
                break;
            }
        }
        wait = std::find(openers.begin(), openers.end(), t.kind) != openers.end();
        acc.push_back(t);
        prev_line = t.line;
    }
    for (std::size_t k = 1; k < blocks.size(); ++k) acc.push_back(Token{"v_right_brace", 999, 1, {}, 0});
    if (!acc.empty() && acc.front().kind == "module") {
        const Token m = acc.front();
        acc.insert(acc.begin(), Token{"v_left_brace", m.line, m.col, {}, 0});
        acc.push_back(Token{"v_right_brace", 999, 1, {}, 0});
    }
    return acc;
}

}  // namespace christine
