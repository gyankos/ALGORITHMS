# Runs EXE, writes its stdout to ACTUAL and fails if it differs from EXPECTED.
execute_process(COMMAND ${EXE} OUTPUT_FILE ${ACTUAL} RESULT_VARIABLE rc)
if(NOT rc EQUAL 0)
  message(FATAL_ERROR "${EXE} exited with ${rc}")
endif()
execute_process(COMMAND ${CMAKE_COMMAND} -E compare_files ${ACTUAL} ${EXPECTED} RESULT_VARIABLE diff)
if(NOT diff EQUAL 0)
  message(FATAL_ERROR "Output differs from the reference.\n  actual:   ${ACTUAL}\n  expected: ${EXPECTED}")
endif()
