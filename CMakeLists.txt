cmake_minimum_required(VERSION 3.20)

project(ALGORITHMS
        VERSION 1.0.0
        DESCRIPTION "Theory of concurrent systems (CCS, HML) and the Matita Dataflow Library in C++"
        LANGUAGES CXX C)

# C++26 with static reflection (P2996) and annotations (P3394): equality and hashing are derived
# from the members (include/util/reflect.hpp).  GCC 16 or later, with -freflection.
set(CMAKE_CXX_STANDARD 26)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU" AND CMAKE_CXX_COMPILER_VERSION VERSION_LESS 16)
  message(FATAL_ERROR "C++26 reflection is needed: GCC 16 or later (found ${CMAKE_CXX_COMPILER_VERSION})")
endif()
# (only where the target is C++26: the vendored IC3ref and MiniSat stay C++11)
add_compile_options($<$<AND:$<COMPILE_LANGUAGE:CXX>,$<STREQUAL:$<TARGET_PROPERTY:CXX_STANDARD>,26>>:-freflection>)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)  # the libraries also go into the Python module

option(MDF_BUILD_EXAMPLES "Build the all_lib example program" ON)
option(MDF_BUILD_TESTS "Build the unit and regression tests" ON)

if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
  set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()
add_compile_definitions(NBUILD)
add_compile_definitions(NDEBUG)
add_library(matita_dataflow
  src/mdf/syntax.cpp
  src/mdf/program.cpp
  src/mdf/analyses.cpp
  src/mdf/print.cpp
  src/mdf/fixed.cpp
  src/mdf/numeric.cpp
  src/mdf/safe_math.cpp
  src/mdf/data.cpp
  src/mdf/eval.cpp
  src/mdf/interval.cpp
  src/mdf/contract.cpp)
add_library(matita_dataflow::matita_dataflow ALIAS matita_dataflow)

target_include_directories(matita_dataflow PUBLIC
  $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
  $<INSTALL_INTERFACE:include>)
target_compile_features(matita_dataflow PUBLIC cxx_std_20)
# exact integers beyond a machine word: GMP (mdf::BigInt)
find_library(GMP_LIBRARY NAMES gmp REQUIRED)
find_path(GMP_INCLUDE_DIR gmp.h REQUIRED)
target_include_directories(matita_dataflow PRIVATE ${GMP_INCLUDE_DIR})
target_link_libraries(matita_dataflow PUBLIC lattice_lib ${GMP_LIBRARY})
if(MSVC)
  target_compile_options(matita_dataflow PRIVATE /W4 /utf-8)
else()
  target_compile_options(matita_dataflow PRIVATE -Wall -Wextra -Wpedantic)
endif()

# --------------------------------------------------------------------------
# Theory of Concurrent Systems: HML and CCS (from jackbergus/theory_of_concurrent_systems)
# --------------------------------------------------------------------------
add_library(hmllib SHARED src/hml/hml_formula.cpp include/hml/hml_formula.h src/hml/system.cpp include/hml/system.h src/hml/Rel.cpp include/hml/Rel.h src/hml/LTS.cpp include/hml/LTS.h src/hml/semantics.cpp include/hml/semantics.h include/hml/hml.h)
target_include_directories(hmllib PUBLIC $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
add_executable(hml examples/main_hml.cpp)
target_link_libraries(hml hmllib)

add_library(ccslib SHARED src/ccs/act.cpp src/ccs/ccs.cpp src/ccs/generate_lts.cpp src/ccs/to_lts.cpp)
target_include_directories(ccslib PUBLIC $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
target_link_libraries(ccslib PUBLIC hmllib)

# --------------------------------------------------------------------------
# Ordered sets, lattices, Galois connections, fixpoints (header-only)
# --------------------------------------------------------------------------
add_library(lattice_lib INTERFACE)
target_include_directories(lattice_lib INTERFACE $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include> $<INSTALL_INTERFACE:include>)
target_compile_features(lattice_lib INTERFACE cxx_std_20)

# --------------------------------------------------------------------------
# COtt: language and small-step semantics from prioritised rules (from LogDS/COtt)
# --------------------------------------------------------------------------
add_library(operational_semantics_lib INTERFACE)
target_include_directories(operational_semantics_lib INTERFACE $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
add_executable(operational_semantics main.cpp)
add_executable(uint_arithmetics examples/uint_arithmetics.cpp)
target_link_libraries(uint_arithmetics operational_semantics_lib)
add_executable(finite_ccs examples/finite_ccs.cpp)
target_link_libraries(finite_ccs operational_semantics_lib hmllib)

# --------------------------------------------------------------------------
# Bridge: While programs (mdf) as LTSs of the HML library (program graphs)
# --------------------------------------------------------------------------
add_library(mdf_lts src/mdf/program_graph.cpp src/mdf/sos.cpp)
target_link_libraries(mdf_lts PUBLIC matita_dataflow hmllib operational_semantics_lib)
# --------------------------------------------------------------------------
# Fresh Register Automata (Tzevelekos, POPL 2011)
# --------------------------------------------------------------------------
add_library(fra_lib src/fra/fra.cpp)
target_include_directories(fra_lib PUBLIC $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
target_compile_features(fra_lib PUBLIC cxx_std_20)

# --------------------------------------------------------------------------
# Finite-control mobile ambients + Multi-CCS, registers, components
# --------------------------------------------------------------------------
add_library(ambient_lib src/ambient/process.cpp src/ambient/calculus.cpp src/ambient/data.cpp src/ambient/architecture.cpp src/ambient/deadcode.cpp src/ambient/cost.cpp)
target_link_libraries(ambient_lib PUBLIC matita_dataflow hmllib operational_semantics_lib fra_lib)
if(NOT MSVC)
  target_compile_options(fra_lib PRIVATE -Wall -Wextra -Wpedantic)
  target_compile_options(ambient_lib PRIVATE -Wall -Wextra -Wpedantic)
endif()

# --------------------------------------------------------------------------
# Ontologies and their alignment (port of datagram-db/simple-ontology-alignment)
# --------------------------------------------------------------------------
include_directories(submodules/eigen)
add_subdirectory(submodules/eigen)
find_package(ZLIB REQUIRED)
find_package(PkgConfig)
if(PkgConfig_FOUND)
  pkg_check_modules(SERD IMPORTED_TARGET serd-0)
endif()
add_library(onto_lib src/onto/java_order.cpp src/onto/schema.cpp src/onto/similarity.cpp src/onto/alignment.cpp)
target_include_directories(onto_lib PUBLIC $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
target_compile_features(onto_lib PUBLIC cxx_std_20)
target_link_libraries(onto_lib PUBLIC Eigen3::Eigen PRIVATE ZLIB::ZLIB)
if(SERD_FOUND)
  target_link_libraries(onto_lib PRIVATE PkgConfig::SERD)
  target_compile_definitions(onto_lib PRIVATE FORMALLOGIC_HAVE_SERD)
  message(STATUS "serd found: OWL/RDF import enabled")
else()
  message(STATUS "serd not found: OWL/RDF import disabled")
endif()
add_library(services_lib src/onto/services.cpp)
target_link_libraries(services_lib PUBLIC onto_lib ambient_lib)
if(NOT MSVC)
  target_compile_options(onto_lib PRIVATE -Wall -Wextra -Wpedantic)
  target_compile_options(services_lib PRIVATE -Wall -Wextra -Wpedantic)
endif()
# The orchestration language (grammar/Orchestration.g4): parser, driver, CLI.
add_library(spec_lib src/spec/parser.cpp src/spec/driver.cpp src/spec/declare.cpp src/spec/reducer.cpp src/spec/bitprecise.cpp src/spec/lrat.cpp src/spec/machine_ops.cpp src/spec/tbox.cpp src/spec/polyhedra.cpp src/spec/generate.cpp src/spec/place.cpp src/spec/ide.cpp src/spec/christine.cpp src/spec/christine_rt.cpp src/spec/christine_native.cpp src/spec/caf.cpp src/spec/parametric.cpp src/spec/latex.cpp src/spec/symbolic.cpp
    src/spec/bisim.cpp)
# Gather all .cpp and .c files in the 'src' directory
file(GLOB CADICAL_SOURCES CONFIGURE_DEPENDS
    "${CMAKE_CURRENT_SOURCE_DIR}/submodules/cadical/src/*.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/submodules/cadical/src/*.c"
)
include_directories(submodules/cadical/src)
add_library(cadical ${CADICAL_SOURCES})
# IC3ref (Bradley's reference IC3) on minisat, reading AIGER: submodules, built as one static library
# IC3ref throws its inductive invariant away; this copy of IC3.cpp keeps it (IC3::invariant_out:
# the cubes of the frames above the one that converged), so that a proof comes with a certificate
# checked independently (spec/bitprecise.cpp).  The submodule itself is untouched.
file(READ ${CMAKE_CURRENT_SOURCE_DIR}/submodules/IC3ref/IC3.cpp IC3REF_SOURCE)
string(REPLACE "namespace IC3 {\n\n  class IC3 {"
               "namespace IC3 {\n\n  std::vector<LitVec>* invariant_out = nullptr;  // (formallogic: the certificate)\n\n  class IC3 {"
               IC3REF_SOURCE "${IC3REF_SOURCE}")
string(REPLACE "        if (fr.borderCubes.empty())\n          return true;"
               "        if (fr.borderCubes.empty()) {  // (formallogic: the inductive invariant, its cubes)\n          if (invariant_out) { invariant_out->clear(); for (size_t j = i + 1; j < frames.size(); ++j) invariant_out->insert(invariant_out->end(), frames[j].borderCubes.begin(), frames[j].borderCubes.end()); }\n          return true;\n        }"
               IC3REF_SOURCE "${IC3REF_SOURCE}")
# its set comparators' operator() are not const (an error with GCC 16's library): made const
string(REPLACE "bool operator()(const LitVec & v1, const LitVec & v2) {"
               "bool operator()(const LitVec & v1, const LitVec & v2) const {"
               IC3REF_SOURCE "${IC3REF_SOURCE}")
string(REPLACE "bool operator()(const Obligation & o1, const Obligation & o2) {"
               "bool operator()(const Obligation & o1, const Obligation & o2) const {"
               IC3REF_SOURCE "${IC3REF_SOURCE}")
string(FIND "${IC3REF_SOURCE}" "invariant_out->clear" IC3REF_PATCHED)
if(IC3REF_PATCHED EQUAL -1)
  message(FATAL_ERROR "IC3ref: the patch exposing its invariant does not apply (submodules/IC3ref/IC3.cpp changed)")
endif()
file(WRITE ${CMAKE_CURRENT_BINARY_DIR}/ic3ref/IC3.cpp "${IC3REF_SOURCE}")
add_library(ic3ref STATIC
    ${CMAKE_CURRENT_BINARY_DIR}/ic3ref/IC3.cpp submodules/IC3ref/Model.cpp submodules/aiger/aiger.c
    submodules/minisat/minisat/core/Solver.cc submodules/minisat/minisat/simp/SimpSolver.cc
    submodules/minisat/minisat/utils/System.cc submodules/minisat/minisat/utils/Options.cc
    src/spec/ic3_bridge.cpp)
target_include_directories(ic3ref PUBLIC submodules/IC3ref submodules/aiger submodules/minisat
    submodules/minisat/minisat/core submodules/minisat/minisat/simp submodules/minisat/minisat/mtl
    submodules/minisat/minisat/utils)
# the 2013 sources predate C++17's checks (a non-const comparator, a friend with a default argument)
set_target_properties(ic3ref PROPERTIES CXX_STANDARD 11 CXX_EXTENSIONS ON)
target_compile_options(ic3ref PRIVATE -w $<$<COMPILE_LANGUAGE:CXX>:-fpermissive>)
set_target_properties(ic3ref PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_link_libraries(ic3ref PUBLIC ZLIB::ZLIB)  # (MiniSat reads gzipped DIMACS)
target_include_directories(spec_lib PRIVATE submodules)
target_compile_definitions(spec_lib PRIVATE FORMALLOGIC_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")
target_link_libraries(spec_lib PUBLIC services_lib hmllib christine_lib PRIVATE cadical ic3ref)
if(NOT MSVC)
  target_compile_options(spec_lib PRIVATE -Wall -Wextra -Wpedantic)
endif()
# Christine: the C++ port of the Christine theorem prover (christine/: its library and tests)
# the kernel of Matita (ng_kernel, Matita 0.99.3), ported: the trusted type checker of CIC
add_library(matita_kernel src/matita/kernel.cpp)
target_include_directories(matita_kernel PUBLIC include)

add_library(christine_lib src/christine/kernel_check.cpp src/christine/ast.cpp src/christine/lexer.cpp src/christine/parser.cpp src/christine/desugar.cpp
            src/christine/typechecker.cpp src/christine/tactics.cpp src/christine/compiler.cpp src/christine/program.cpp)
target_include_directories(christine_lib PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_definitions(christine_lib PRIVATE CHRISTINE_DIR="${CMAKE_CURRENT_SOURCE_DIR}/christine")
find_package(Threads REQUIRED)
target_link_libraries(christine_lib PUBLIC Threads::Threads matita_kernel)
if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
  target_compile_options(christine_lib PRIVATE -Wall -Wextra -Wpedantic)
endif()
add_executable(christine tools/christine.cpp)
target_link_libraries(christine PRIVATE christine_lib)

add_executable(orchestrate tools/orchestrate.cpp)
target_link_libraries(orchestrate PRIVATE spec_lib)

# The Python module of the IDE's server (tools/ide): the orchestration language as a library, via
# nanobind (pip install -r tools/ide/requirements.txt; cmake -DFORMALLOGIC_PYTHON=ON).
option(FORMALLOGIC_PYTHON "Build the Python module formallogic (nanobind) for the IDE" OFF)
if(FORMALLOGIC_PYTHON)
  find_package(Python 3.9 COMPONENTS Interpreter Development.Module REQUIRED)
  execute_process(COMMAND "${Python_EXECUTABLE}" -m nanobind --cmake_dir
                  OUTPUT_STRIP_TRAILING_WHITESPACE OUTPUT_VARIABLE nanobind_ROOT)
  add_subdirectory(${CMAKE_CURRENT_SOURCE_DIR}/submodules/nanobind)
  include_directories(submodules/nanobind/include)
  nanobind_add_module(formallogic python/formallogic_module.cpp)
  target_link_libraries(formallogic PRIVATE spec_lib)
  set_target_properties(formallogic PROPERTIES BUILD_RPATH "$ORIGIN" INSTALL_RPATH "$ORIGIN")
endif()

add_executable(ccs examples/main_ccs.cpp)
target_link_libraries(ccs ccslib)

if(MDF_BUILD_EXAMPLES)
  add_executable(data_mesh examples/data_mesh.cpp)
  target_link_libraries(data_mesh PRIVATE services_lib)
  add_executable(services examples/services.cpp)
  target_link_libraries(services PRIVATE services_lib)
  add_executable(onto_align examples/onto_align.cpp)
  target_link_libraries(onto_align PRIVATE onto_lib)
  add_executable(ambients examples/ambients.cpp)
  target_link_libraries(ambients PRIVATE ambient_lib mdf_lts)
  foreach(example all_lib compare program_graph numeric sos contracts)
    add_executable(${example} examples/${example}.cpp)
    target_link_libraries(${example} PRIVATE matita_dataflow mdf_lts ccslib)
    if(MSVC)
      target_compile_options(${example} PRIVATE /utf-8)
    endif()
  endforeach()
endif()

if(MDF_BUILD_TESTS)
  enable_testing()
  add_executable(mdf_tests tests/test_main.cpp)
  target_link_libraries(mdf_tests PRIVATE matita_dataflow)
  if(MSVC)
    target_compile_options(mdf_tests PRIVATE /utf-8)
  endif()
  add_test(NAME unit_tests COMMAND mdf_tests)

  add_executable(numeric_tests tests/test_numeric.cpp)
  target_link_libraries(numeric_tests PRIVATE matita_dataflow)
  add_test(NAME numeric_tests COMMAND numeric_tests ${CMAKE_CURRENT_SOURCE_DIR}/tests/numeric/vectors.txt)

  add_executable(safe_math_tests tests/test_safe_math.cpp)
  target_link_libraries(safe_math_tests PRIVATE matita_dataflow)
  add_test(NAME safe_math_tests COMMAND safe_math_tests ${CMAKE_CURRENT_SOURCE_DIR}/tests/numeric/cmath_vectors.txt)

  add_executable(eval_tests tests/test_eval.cpp)
  target_link_libraries(eval_tests PRIVATE matita_dataflow)
  add_test(NAME eval_tests COMMAND eval_tests)

  add_executable(lattice_tests tests/test_lattice.cpp)
  target_link_libraries(lattice_tests PRIVATE lattice_lib)
  add_test(NAME lattice_tests COMMAND lattice_tests)

  add_executable(contract_tests tests/test_contract.cpp)
  target_link_libraries(contract_tests PRIVATE matita_dataflow)
  add_test(NAME contract_tests COMMAND contract_tests)

  add_executable(fra_tests tests/test_fra.cpp)
  target_link_libraries(fra_tests PRIVATE fra_lib)
  add_test(NAME fra_tests COMMAND fra_tests)

  if(MDF_BUILD_EXAMPLES)
    add_test(NAME data_mesh_example COMMAND data_mesh --quick)
  endif()
  add_executable(onto_tests tests/test_onto.cpp)
  target_link_libraries(onto_tests PRIVATE services_lib)
  target_compile_definitions(onto_tests PRIVATE ONTO_DATA_DIR="${CMAKE_CURRENT_SOURCE_DIR}/tests/onto/data")
  add_test(NAME onto_tests COMMAND onto_tests)

  add_executable(christine_tests tests/test_christine.cpp)
  target_link_libraries(christine_tests PRIVATE christine_lib)
  target_compile_options(christine_tests PRIVATE -frounding-math -ffp-contract=off)
  # every object of Matita's compiled library checks here as it did in Matita; ill-typed ones are refused
  add_executable(test_matita_kernel tests/test_matita_kernel.cpp)
  target_link_libraries(test_matita_kernel PRIVATE matita_kernel)
  add_test(NAME matita_kernel_tests COMMAND sh -c "gzip -dc ${CMAKE_CURRENT_SOURCE_DIR}/tests/matita/library.sexp.gz | $<TARGET_FILE:test_matita_kernel>")
  add_test(NAME christine_tests COMMAND christine_tests ${CMAKE_CURRENT_SOURCE_DIR}/christine)
  add_executable(christine_spec_tests tests/test_christine_spec.cpp)
  target_link_libraries(christine_spec_tests PRIVATE spec_lib)
  add_test(NAME christine_spec_tests COMMAND christine_spec_tests ${CMAKE_CURRENT_SOURCE_DIR}/examples/specs)
  # "Generate CAF (C++)": each example's project built and run, its clients answering as simulated
  # (slow: a C++ build per example; CAF_ROOT=prefix in the environment also builds the actors)
  add_test(NAME caf_projects COMMAND sh ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_caf.sh $<TARGET_FILE:orchestrate>
           ${CMAKE_CURRENT_SOURCE_DIR}/examples/specs ${CMAKE_CURRENT_BINARY_DIR}/caf_projects)
  set_tests_properties(caf_projects PROPERTIES TIMEOUT 7200 LABELS slow)
  # the language guide's examples (examples/guide): each one is certified (exit status 0)
  add_test(NAME guide_examples COMMAND sh -c "for f in ${CMAKE_CURRENT_SOURCE_DIR}/examples/guide/*.orch; do $<TARGET_FILE:orchestrate> \"$f\" > /dev/null || { echo \"not certified: $f\"; exit 1; }; done")
  # the documentation's numbered references are rendered from tools/docs/bibliography.py
  find_program(DOCS_PYTHON python3)
  if(DOCS_PYTHON)
    add_test(NAME docs_references COMMAND ${DOCS_PYTHON} ${CMAKE_CURRENT_SOURCE_DIR}/tools/docs/references.py --check)
    # natural language to the language: the GBNF grammar (up to date with the g4, deriving every
    # example), the training data, the chat (tools/nl2orch; pytest, and fastapi for the service)
    add_test(NAME nl2orch_tests COMMAND ${DOCS_PYTHON} -m pytest -q ${CMAKE_CURRENT_SOURCE_DIR}/tools/nl2orch/test_nl2orch.py)
    set_tests_properties(nl2orch_tests PROPERTIES ENVIRONMENT ORCHESTRATE=$<TARGET_FILE:orchestrate>)
  endif()
  # the same through the actors, CAF built once from its submodule (submodules/actor-framework)
  if(EXISTS ${CMAKE_CURRENT_SOURCE_DIR}/submodules/actor-framework/CMakeLists.txt)
    add_test(NAME caf_actors COMMAND sh ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_caf.sh $<TARGET_FILE:orchestrate>
             ${CMAKE_CURRENT_SOURCE_DIR}/examples/specs ${CMAKE_CURRENT_BINARY_DIR}/caf_actors)
    set_tests_properties(caf_actors PROPERTIES TIMEOUT 7200 LABELS slow ENVIRONMENT CAF=submodule)
  endif()
  add_executable(spec_tests tests/test_spec.cpp)
  target_link_libraries(spec_tests PRIVATE spec_lib)
  target_compile_definitions(spec_tests PRIVATE SPEC_DIR="${CMAKE_CURRENT_SOURCE_DIR}/examples/specs")
  add_test(NAME spec_tests COMMAND spec_tests)
  add_executable(fpu_tests tests/test_fpu.cpp)
  target_include_directories(fpu_tests PRIVATE include submodules)
  target_link_libraries(fpu_tests PRIVATE matita_dataflow)
  target_compile_options(fpu_tests PRIVATE -frounding-math -ffp-contract=off)
  add_test(NAME fpu_tests COMMAND fpu_tests)
  add_executable(reducer_tests tests/test_reducer.cpp)
  target_link_libraries(reducer_tests PRIVATE spec_lib cadical)
  add_test(NAME reducer_tests COMMAND reducer_tests)
  add_test(NAME orchestrate_data_mesh COMMAND orchestrate ${CMAKE_CURRENT_SOURCE_DIR}/examples/specs/data_mesh.orch)
  find_program(JAVA_EXECUTABLE java)
  if(JAVA_EXECUTABLE AND EXISTS /usr/share/java/antlr4-4.9.2.jar)
    add_test(NAME grammar_conformance COMMAND sh ${CMAKE_CURRENT_SOURCE_DIR}/tests/spec/check_grammar.sh)
  endif()

  add_executable(ambient_tests tests/test_ambient.cpp)
  target_link_libraries(ambient_tests PRIVATE ambient_lib mdf_lts)
  add_test(NAME ambient_tests COMMAND ambient_tests)

  add_executable(cott_tests tests/test_cott.cpp)
  target_link_libraries(cott_tests PRIVATE operational_semantics_lib)
  add_test(NAME cott_tests COMMAND cott_tests)
  add_test(NAME finite_ccs_example COMMAND finite_ccs)
  add_test(NAME uint_arithmetics_example COMMAND uint_arithmetics)
  set_tests_properties(uint_arithmetics_example PROPERTIES PASS_REGULAR_EXPRESSION "DIV: 1.*equality checks: ok")

  add_executable(sos_tests tests/test_sos.cpp)
  target_link_libraries(sos_tests PRIVATE mdf_lts)
  target_include_directories(sos_tests PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/examples)
  add_test(NAME sos_tests COMMAND sos_tests)

  add_executable(hml_tests tests/test_hml.cpp)
  target_link_libraries(hml_tests PRIVATE hmllib)
  add_test(NAME hml_tests COMMAND hml_tests)

  add_executable(bridge_tests tests/test_bridge.cpp)
  target_link_libraries(bridge_tests PRIVATE mdf_lts ccslib)
  add_test(NAME bridge_tests COMMAND bridge_tests)

  if(MDF_BUILD_EXAMPLES)
    # Regression test: the output of all_lib must match, byte for byte, the
    # output of tests/reference/matita_reference.py, a literal Python
    # transliteration of the original .ma files.
    add_test(NAME all_lib_matches_reference
             COMMAND ${CMAKE_COMMAND}
                     -DEXE=$<TARGET_FILE:all_lib>
                     -DEXPECTED=${CMAKE_CURRENT_SOURCE_DIR}/tests/reference/all_lib.expected
                     -DACTUAL=${CMAKE_CURRENT_BINARY_DIR}/all_lib.actual
                     -P ${CMAKE_CURRENT_SOURCE_DIR}/tests/compare_output.cmake)
    add_test(NAME compare_runs COMMAND compare)
    set_tests_properties(compare_runs PROPERTIES FAIL_REGULAR_EXPRESSION "WORKLIST DISAGREES")
  endif()
endif()

include(GNUInstallDirs)
target_include_directories(fra_lib PUBLIC $<INSTALL_INTERFACE:include>)
install(TARGETS matita_dataflow lattice_lib fra_lib EXPORT matita_dataflowTargets
        ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
        LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR})
install(DIRECTORY include/mdf include/lattice include/fra DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
# The ambient calculus and its dependencies (HML, COtt), as plain libraries and headers.
install(TARGETS hmllib ambient_lib onto_lib services_lib spec_lib orchestrate
        ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
        LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}
        RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
install(DIRECTORY include/ambient include/hml include/operational_semantics include/onto include/spec
        DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
install(EXPORT matita_dataflowTargets
        NAMESPACE matita_dataflow::
        DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/matita_dataflow)
