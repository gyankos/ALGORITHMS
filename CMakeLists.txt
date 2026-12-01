cmake_minimum_required(VERSION 3.16)

project(matita_dataflow
        VERSION 1.0.0
        DESCRIPTION "C++ port of the Matita Dataflow Library (Giacomo Bergami, 2013)"
        LANGUAGES CXX)

option(MDF_BUILD_EXAMPLES "Build the all_lib example program" ON)
option(MDF_BUILD_TESTS "Build the unit and regression tests" ON)

if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
  set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()

add_library(matita_dataflow
  src/mdf/syntax.cpp
  src/mdf/program.cpp
  src/mdf/analyses.cpp
  src/mdf/print.cpp
  src/mdf/fixed.cpp)
add_library(matita_dataflow::matita_dataflow ALIAS matita_dataflow)

target_include_directories(matita_dataflow PUBLIC
  $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
  $<INSTALL_INTERFACE:include>)
target_compile_features(matita_dataflow PUBLIC cxx_std_20)
if(MSVC)
  target_compile_options(matita_dataflow PRIVATE /W4 /utf-8)
else()
  target_compile_options(matita_dataflow PRIVATE -Wall -Wextra -Wpedantic)
endif()

if(MDF_BUILD_EXAMPLES)
  foreach(example all_lib compare)
    add_executable(${example} examples/${example}.cpp)
    target_link_libraries(${example} PRIVATE matita_dataflow)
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
install(TARGETS matita_dataflow EXPORT matita_dataflowTargets
        ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
        LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR})
install(DIRECTORY include/mdf DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
install(EXPORT matita_dataflowTargets
        NAMESPACE matita_dataflow::
        DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/matita_dataflow)
