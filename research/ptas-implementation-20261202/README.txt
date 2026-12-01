Tournament feedback arc sets — approximation algorithm and finite machine components

TournamentNaturalAnswer.original_quality proves the quality clause of the original
challenge. For every positive rational ε and tournament, originalAnswer ε input
is the rank list of a permutation π. For every comparison permutation σ,

    cost(π) ≤ (1 + ε) · cost(σ).

Cost counts backward arcs. The algorithm handles empty tournaments and
tournaments with optimal cost zero. TournamentNaturalAnswer.original_output_length
proves that its original binary output, with one comma-delimited field per
vertex, has length at most the original input length minus three.

High-level computation

The interval solver fills an explicit table by increasing interval width and
selects among a deterministic additive candidate and splits from shorter rows.
The table holds exactly binom(n+2, 2) entries for n vertices, including all
empty intervals. This counts stored permutations. For positive sample scale t,
the natural greedy score is t² times the rational objective and therefore
preserves ties. The tolerance numerator and denominator determine the dense
oracle parameters without graph-dependent rational arithmetic.

TournamentNaturalAnswer.answerNat accepts three natural header fields and the
row-major matrix suffix. It returns a list whose entries are the ranks of
vertices in vertex-number order. The implementation currently calls lozeio's
localAnswer and uses permutations inside the interval solver.
TournamentListLocalSearch.algorithm_eq_answer separately proves that an
executable list preprocessor gives precisely the same ranks. It computes
indegrees, breaks ties by vertex number, then takes the first cheaper move from
the n² source/destination choices per round, for at most n² rounds. The list
result obeys the single-vertex local optimality and factor-five cost bounds.

Finite-machine execution

TournamentTM2ParsedSquare.parsed_square_in_time starts a single fixed finite
TM2 at initList on the original matrix word. At its live continuation the
three unary header values a, b, n, a copy of n, n² and the original matrix
are all present. The bound is 16·N + 4·(a+b) + 4 transitions, where N is the
input word length. The bound is linear in N for fixed tolerance fields.
The bundle also includes the following separately checked machine interfaces.

* TournamentTM2MatrixAddress.clean_in_time computes the row-major address,
  reads a bit and clears the address. It restores the matrix and input
  counters and pushes just the bit onto the caller's output stack.
  Its time bound is 5n² + 4n transitions on valid coordinates.

* TournamentTM2EncodeNatural.caller_exact consumes a unary rank, prepends the
  original binary field and comma to an arbitrary output suffix, clears its
  work stacks and preserves the caller's other stacks.
  encode_outputs_in_time certifies the standalone run through canonical halt
  in at most 2n + 3·bitlength(n) + 4 transitions.

* TournamentTM2Cleanup.plan_to_output runs a static cleanup plan, preserves
  the designated output stack, clears every listed work stack and halts. When
  the plan covers all work stacks, the final bank contains only the output.
  Its bound sums the initial lengths of the listed stacks, one end test per
  listed stack, and one halt step.

Records, full-ranking cost and original-input precision

Unary records store each natural as that many tokens followed by a comma.
The new read, copy and replace machines preserve caller data. Indexed read
restores the record and index in at most twice the record length; indexed
replacement accounts for the scanned prefix, discarded field and copied new
field. RecordCopy handles all six original alphabet symbols. UnaryCompare
returns the exact ordering while restoring both inputs. RankCompare reads
two record fields, compares them and clears its temporary value stacks.
The counted-loop certificate executes real bodies in the same program and
accounts for each dispatch and the terminating test.

TournamentTM2RankingCost.cost_in_time uses counted loops, MatrixAddress and
rank-record reads and comparisons
to sum every backward arc. It accepts any Boolean matrix and a permutation,
preserves both, restores the counters and adds precisely the original cost
to a caller accumulator. Its bound is 13n^4+4n^3+5n^2+6n+3, or at most
17N^2+11N+3 in original encoded word length N. This is the cost subroutine
starting with loaded unary records; it does not include parsing or searching
for an optimal ranking. Caller interfaces permit stack renaming and return
to a live continuation at the same transition cost.

TournamentUnaryRecordStorage.full_table_length bounds the actual unary
serialization of the interval memo table by (n+2)^4 symbols, including
width/start fields and delimiters. A single permutation record has at most
n^2 symbols. These are storage bounds; the full table controller is pending.

TournamentTM2ParsedDenseAccuracy.parse_dense_accuracy_in_time starts ONE
fixed twelve-stack finite machine at initList on the original word. It
parses a,b,n, computes the unreduced dense fields a^3 and 28000000000*b^3,
then runs the actual division/multiplication routines for the bucket count
and sample scale. It ends at the live accuracy continuation; it does not
yet emit the ranking or perform canonical halt. The graph, n, original
fields and dense fields survive.
original_parameters proves these two counts are exactly those required by
the original approximation algorithm. The proven transition bound is
8N+4(a+b)+parameterTime(a,b), hence linear in graph input length for each
fixed tolerance. The precision-dependent constant is very large; this is
a theoretical runtime certificate. The multiplier is built from 21 short
fixed stages, each with at most seven consecutive pushes.

The reusable AccuracyParameters subroutine also has an explicit bound
44b^2+60b+26 for positive rational precision of denominator b. UnaryDivision
handles both floor and ceiling division, preserving the divisor and caller
stacks, with a zero-divisor boundary case defined and proved separately.

TournamentTM2DegreeRecord.degrees_in_time creates the full indegree record
in vertex order from the loaded original matrix. Its fixed controller
restores the matrix and counters and retains both an existing record suffix
and arbitrary caller data. The time bound is 5n^4+4n^3+5n^2+8n+3 and the
degree record uses at most n(n+1) symbols, for any Boolean matrix. CountRecord
supplies the reusable two-loop controller and proves the record order and
actual dispatch/field-emission costs.

TournamentTM2Borda.borda_in_time connects that degree pass and the degree/ID
comparison pass inside one fixed finite controller. It creates exactly the
rank list TournamentListLocalSearch.borda, retaining the degree record,
matrix and caller suffixes, within 13n^4+14n^3+12n^2+16n+6 transitions.
Its start configuration already holds the matrix and unary n; the combined
original-input precision prelude and Borda controller are still separate.

TournamentTM2Relocate.machine_candidate constructs the exact original
single-vertex insertion permutation in at most 11n^2+10n+3 transitions.
It preserves the source ranking, vertex/position indices, output suffix
and caller stacks. It is a candidate generator; selection of the first
strictly improving candidate and the complete local-search loop are pending.

Open part of the challenge

The remaining construction is one finite TM2 which, from the original input
word, produces the entire sequence of ranking fields in the specified halt
configuration. This includes connecting the precision prelude to the full
controller, connecting the Borda and candidate subroutines into the full
first-improving local-search preprocessor, dense branch
enumeration and scoring, interval-table access and comparison, composing the
permutation, and emitting the full ranking. The controller needs a proved
polynomial time bound in the original input length for each fixed ε, including
data access, copying, serialization and cleanup. Table sizes, candidate counts
and high-level loop bounds describe separate quantities. The individual
machine certificates account for transitions of their respective programs.

Provenance

The original challenge contributes Input, Tolerance, IsTournament, cost,
encodeNatural and encodeInput. Its unfinished main declaration is omitted.
The mathematical section of csjune's R1 reduction is included through
interval_dp_approx_bound. Its credit to @anywheredoor for notes 793772 and
794354 is retained. The local-search preprocessor is due to lozeio, team notes
907590, 907592 and 907593. Claire Mathieu and Warren Schudy developed the
interval analysis. Don Coppersmith, Lisa Fleischer and Atri Rudra proved the
indegree approximation. The additive algorithm, interval programs, list
adapters and machine components are from the Kirima-sharo research workspace.
This research is distributed under the repository's Apache-2.0 license.

Pinned R1 source:
https://github.com/csjune/open-math-agents/blob/cd5137adb527f566af53f0f38a92c8bdf50ca0d7/reductions/opg-ptas-for-feedback-arc-set-in-tournaments.R1.lean

Reproduction

TournamentImplementationResearch.lean imports Mathlib alone. The 64 local
source modules appear once in dependency order. source-sha256.json records
the original snapshot hash for each input and the SHA-256 hashes of the
assembled source and independent checker. Use Lean 4.33.1 and the Mathlib
revision pinned by formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Within that Lake environment, from this directory, compile the bundle with

    lean -R . -o TournamentImplementationResearch.olean TournamentImplementationResearch.lean

Add this directory to LEAN_PATH and run

    lean -R . VerifyImplementation.lean

build.log and verification.log record the two runs. The checker audits the
quality and execution declarations, compares the two original encodings by
definitional equality, and executes both high-level rankings and concrete
machine transitions, including nonempty caller stacks and output suffixes.

Both commands exited with status 0. The source build reported 15 unused-simp
warnings inside the preserved R1 excerpt. The independent declaration
audits found only propext, Classical.choice and Quot.sound. The checker
returned [2,0,1] for a directed three-cycle. On a four-vertex tournament the
list preprocessor reduced cost from 3 to 2 to 1. All 112 parsed-square cases,
all 16 addressed reads on a four-vertex matrix and both cleanup cases passed.
The unary encoder emitted the expected fields for 0, 1, 2, 4, 6, 13 and 258,
retaining an existing suffix and caller stack in every case.

The expanded checker additionally executes the actual record routines,
comparators, loops, division and full-ranking cost machines. Full cost is
checked on all eight three-vertex tournaments and all six permutations,
and on all sixteen two-vertex Boolean matrices and both permutations.
The general parameter circuit passes all 25 inputs 0 <= a,b <= 4; the
original-header parameter pipeline passes 64 cases. The full dense prelude
is executed on 24 zero-denominator boundary cases, inspecting all twelve
stacks. Positive denominators are covered by the kernel-checked symbolic
theorem; the enormous real dense constant is not executed on a positive
denominator in the sample checks. The multiplier is separately exercised
with smaller factors and a positive denominator.
The degree-record controller passes all 512 Boolean three-by-three matrices,
including loops and matrices that are not tournaments, checking every stack.
The relocation controller passes 520 concrete configurations, including
nonempty suffixes and independent caller stacks.

