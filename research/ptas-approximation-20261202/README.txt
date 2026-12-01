Tournament feedback arc sets — executable multiplicative approximation

TournamentIntervalMemoApproximation.algorithm takes a positive rational ε and a
Boolean adjacency matrix and returns a permutation of the vertices. Its
multiplicative_bound theorem proves that on every tournament, for every
comparison permutation π,

    cost(algorithm ε input) ≤ (1 + ε) · cost(π).

Here cost counts backward arcs. The theorem also covers zero optimal cost and
the empty tournament. The ranking is computed from ε and the matrix alone.

The program sorts by indegree, searches for improving single-vertex moves,
and builds a table of intervals in the resulting order, by increasing width.
Each entry compares the deterministic additive candidate with candidates
obtained by joining two child rankings stored in earlier rows. For n vertices,
TournamentIntervalMemo.full_table_entries proves that the table stores exactly
binom(n+2, 2) permutations, including the n+1 empty intervals. The lookup_build
theorem identifies every legal entry with the recursive solution. The theorem
TournamentIntervalMemoApproximation.algorithm_eq_reference proves equality
with TournamentIntervalDPApproximation.algorithm, including its tie breaks.

The original challenge also requires a uniform finite TM2 implementation and
a polynomial bound on its execution time for each fixed ε. Compiling the
complete algorithm and bounding all operations, including candidate search,
table access, and permutation handling, remain open.

Provenance

The original challenge supplies Input, Tolerance, IsTournament, cost,
encodeNatural, and encodeInput. Its unfinished main declaration is omitted.
The mathematical section of csjune's R1 reduction is reproduced through
interval_dp_approx_bound. Section 6's three machine hypotheses and conditional
main are omitted. The excerpt preserves csjune's credit to @anywheredoor for
the interval-memoization discussion in notes 793772 and 794354.

    https://github.com/csjune/open-math-agents/blob/cd5137adb527f566af53f0f38a92c8bdf50ca0d7/reductions/opg-ptas-for-feedback-arc-set-in-tournaments.R1.lean

Uses lozeio's local-search preprocessor from team notes 907590, 907592, and
907593. The deterministic interval analysis is due to Claire Mathieu and
Warren Schudy. The indegree-order approximation is due to Don Coppersmith,
Lisa Fleischer, and Atri Rudra. The Kirima-sharo research workspace supplies
the executable additive approximation, interval recurrence, table and integration.
The source module names are recorded in the single-file bundle. The manifest
lists SHA-256 hashes of the full local input files and the assembled source.
Repository license: Apache-2.0.

Validation

TournamentApproximationResearch.lean imports only Mathlib. Use Lean 4.33.1
with the Mathlib revision pinned by formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build the bundle in that Lake
environment and add the output directory to Lean's module search path before
checking VerifyApproximation.lean.

Compilation and the independent import both exited successfully. build.log
retains 15 warnings about unused simplification arguments in the R1 excerpt.
verification.log records the table-backed theorem signature and its dependencies
on propext, Classical.choice and Quot.sound. At ε = 100000 the two opposite
orientations on two vertices returned [0,1] and [1,0], each at cost zero.
The empty tournament returned [] at cost zero. A three-vertex table built with
the identity local oracle contained ten permutations. WORKSPACE represents the
local checkout prefix in these logs.
