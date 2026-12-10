theory Flat_Steps
  imports Public_Rate Audit
begin

text \<open>Every step of the public solver is flat. The time of a program in \<open>Tick\<close> is the sum of the
  charges of its steps, so the time bounds above are only as good as the charges. This theory checks
  them mechanically, by \<open>Flat_Audit.check\<close>, over every program reachable from \<open>rpublic\<close>:

  \<^item> A step \<open>step c e\<close> has a numeral charge \<open>c\<close> and a value \<open>e\<close> of constant size: arithmetic,
    comparisons, bit operations, projections, array reads and writes, constructors, and helper
    constants whose own equations are of that form. No list operation that walks a list, and no
    equality of lists.
  \<^item> Three exceptions, each charged at least its work: an allocation
    \<open>step (n + 1) (replicate n x)\<close> or \<open>step (n + 1) [0..<n]\<close>; a power of two or a left shift, as
    the whole value of its own step; and padding \<open>step k ()\<close>, which only adds time.
  \<^item> Calls pass values of constant size, closures whose bodies are of constant size, and
    programs; a loop combinator takes its charge per iteration as a parameter, and every call
    passes it a positive numeral. Every path through a program pays at least one step, so the
    number of steps bounds the number of calls.

  A step that reads or writes an array, pushes or pops at one of its ends, or takes its tail, is
  \<open>O(1)\<close> only if the list is the array, changed in place. A second audit, \<open>Own_Audit.check\<close>,
  checks that the programs may be run so: over every program reachable from \<open>rpublic\<close>, at the
  types it is called with, no list is used after a step changed it, and no list that is stored in
  two places, or stored and still used, is ever changed (see the comment at the top of
  \<open>Own_Audit.ML\<close>, and the tests in \<open>Audit\<close>).

  With the word size of \<open>rpublic_mag\<close>, a flat step is then \<open>O(1)\<close> operations of a word RAM, so
  the time \<open>ttime\<close> is the running time on a word RAM up to a constant factor. Each check fails
  the build if any program breaks a rule.\<close>

ML \<open>
  val (flat_programs, flat_offences) = Flat_Audit.check @{context} @{const_name rpublic};
  val _ = if null flat_offences
    then writeln ("Every step is flat in the " ^ string_of_int (length flat_programs) ^ " programs reachable from rpublic.")
    else error (cat_lines ("Steps that are not flat:" :: flat_offences));
  val (_, own_programs, own_conflicts) = Own_Audit.check @{context} @{const_name rpublic};
  val _ = if null own_conflicts
    then writeln ("Every list is changed in place only where no other use sees it, in the " ^
      string_of_int (length own_programs) ^ " programs and types reachable from rpublic.")
    else error (cat_lines ("Lists that are not used linearly:" :: own_conflicts));
\<close>

end
