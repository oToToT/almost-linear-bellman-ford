# Copy LLVM IR from IN to OUT without its target lines.
# Isabelle-LLVM hardcodes an x86-64 Linux triple and data layout; without them
# Clang compiles the module for the host (it still notes that it filled in the
# empty triple, which CMakeLists.txt silences). The proofs depend on neither.
file(READ "${IN}" text)
string(REGEX REPLACE "target (datalayout|triple) = \"[^\"]*\"\n" "" text "${text}")
file(WRITE "${OUT}" "${text}")
