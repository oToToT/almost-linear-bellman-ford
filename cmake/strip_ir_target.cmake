# Copy LLVM IR from IN to OUT without its target lines.
# Isabelle-LLVM hardcodes an x86-64 Linux triple and data layout; without them
# Clang compiles the module for the host (it still notes that it filled in the
# empty triple, which CMakeLists.txt silences). The proofs depend on neither.
#
# The Isabelle-LLVM sorting library (functions named Sorting_*) appears in
# several modules as identical copies; making it linkonce_odr lets the linker
# keep one when a program uses more than one module.
file(READ "${IN}" text)
string(REGEX REPLACE "target (datalayout|triple) = \"[^\"]*\"\n" "" text "${text}")
string(REGEX REPLACE "\ndefine ([^@\n]*)@Sorting_" "\ndefine linkonce_odr \\1@Sorting_" text "${text}")
file(WRITE "${OUT}" "${text}")
