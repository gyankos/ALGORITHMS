// formallogic -- christine: the terminal of the Christine theorem prover (C++ port).
//   christine                 the interactive REPL (Theorem ... tactics ... Qed., Print, expressions)
//   christine test FILE...    checks modules, printing what `mix christine.test` prints
//   christine check FILE      the same, for one file, with the exit status
//   --original                desugar recursive definitions as the original does (bugs included)
// GNU GPL v3 or later (see COPYING).
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#include "christine/christine.hpp"

namespace {

int test(const std::vector<std::string>& files, bool verbose) {
    std::cout << "Running Christine tests...\n";
    int ok = 0, failed = 0;
    for (const auto& file : files) {
        std::cout << "⚙ Testing " << file << "... \n";
        std::ifstream in(file, std::ios::binary);
        std::stringstream ss;
        ss << in.rdbuf();
        std::string base = file.substr(file.find_last_of('/') == std::string::npos ? 0 : file.find_last_of('/') + 1);
        if (base.size() > 10 && base.ends_with(".christine")) base.resize(base.size() - 10);
        std::string out;
        try {
            christine::Compiled c;
            christine::with_big_stack([&] { c = christine::compile_module(ss.str(), out, christine::Paths::standard(), verbose); });
            std::cout << out;
            if (c.ok) {
                std::cout << "✓ OK (" << c.module << ")\n";
                ++ok;
            } else {
                std::cout << "✗ ERROR(" << base << ")\n    " << c.error << "\n";
                ++failed;
            }
        } catch (const std::exception& e) {
            std::cout << out << "✗ FAILED(" << base << ")\n    Internal Error: " << e.what() << ". Use --verbose for details.\n";
            ++failed;
        }
    }
    const std::string rule = [] {
        std::string r;
        for (int i = 0; i < 40; ++i) r += "─";
        return r;
    }();
    std::cout << "\n" << rule << "\nTest Summary:\n  Total:     " << ok + failed << "\n  Success:   " << ok << "\n  Failures:  " << failed
              << "\n" << rule << "\n";
    return failed ? 1 : 0;
}

}  // namespace

int main(int argc, char** argv) {
    std::vector<std::string> args(argv + 1, argv + argc);
    bool verbose = false;
    std::erase_if(args, [&](const std::string& a) { return a == "--verbose" ? (verbose = true) : false; });
    std::erase_if(args, [&](const std::string& a) { return a == "--original" ? (christine::options().original_desugaring = true) : false; });
    if (!args.empty() && (args[0] == "test" || args[0] == "check")) return test({args.begin() + 1, args.end()}, verbose);
    if (!args.empty()) {
        std::cerr << "usage: christine [test|check FILE...] [--verbose]\n";
        return 2;
    }
    int status = 0;
    christine::with_big_stack([&] {
        christine::Repl repl;
        std::cout << repl.banner() << std::flush;
        std::string line;
        while (true) {
            std::cout << repl.prompt() << std::flush;
            if (!std::getline(std::cin, line)) break;
            std::string out;
            const bool more = repl.line(line, out);
            std::cout << out << std::flush;
            if (!more) break;
        }
    });
    return status;
}
