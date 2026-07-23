if(NOT DEFINED ALBF_SSSP OR NOT DEFINED GRAPH_INPUT)
    message(FATAL_ERROR "cli_default_test requires ALBF_SSSP and GRAPH_INPUT")
endif()

execute_process(
    COMMAND "${ALBF_SSSP}"
    INPUT_FILE "${GRAPH_INPUT}"
    OUTPUT_VARIABLE default_stdout
    ERROR_VARIABLE default_stderr
    RESULT_VARIABLE default_status)
if(NOT default_status EQUAL 0)
    message(FATAL_ERROR
            "no-argument albf_sssp failed (${default_status}): ${default_stderr}")
endif()
string(FIND "${default_stderr}" "algorithm=almost-linear" default_marker)
if(default_marker EQUAL -1)
    message(FATAL_ERROR
            "no-argument albf_sssp did not dispatch to almost-linear: ${default_stderr}")
endif()

execute_process(
    COMMAND "${ALBF_SSSP}" shortcutting
    INPUT_FILE "${GRAPH_INPUT}"
    OUTPUT_VARIABLE legacy_stdout
    ERROR_VARIABLE legacy_stderr
    RESULT_VARIABLE legacy_status)
if(NOT legacy_status EQUAL 0)
    message(FATAL_ERROR
            "explicit shortcutting mode failed (${legacy_status}): ${legacy_stderr}")
endif()
string(FIND "${legacy_stderr}" "algorithm=shortcutting" legacy_marker)
if(legacy_marker EQUAL -1)
    message(FATAL_ERROR
            "explicit shortcutting mode was not retained: ${legacy_stderr}")
endif()
