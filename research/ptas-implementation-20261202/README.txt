Polynomial-time approximation for feedback arc sets in tournaments
Research snapshot for opg-ptas-for-feedback-arc-set-in-tournaments
2 December 2026

The theorem

The Lean kernel checked TournamentTM2MasterCertificate.solution against
the full original problem statement. One fixed finite 162-stack machine
reads the original binary input, computes a ranking, writes its ranks in
vertex-number order using the specified binary encoding, and halts with
only the output word on the designated stack.

For every positive rational tolerance ε there is a polynomial in the
encoded input length that bounds the number of actual machine transitions
on every Boolean adjacency matrix. The machine is the same for every ε;
the polynomial can depend on ε. For tournament inputs the output is a
permutation, and its number of backward arcs is at most (1+ε) times that
of every comparison permutation. This includes tournaments of optimal
cost zero. The declaration original_run in the same namespace supplies
the concrete bounded run, and budget_le proves its polynomial bound.

The machine parses the tolerance, finds a locally optimal initial ranking,
reorders the matrix, and solves an interval dynamic program. Each interval
compares a deterministic dense candidate, the identity where applicable,
and candidates obtained from proper splits. The machine reconstructs the
ranking in the original vertex coordinates, encodes it and clears its
work stacks. The time certificate counts TM2 transitions through these
stages, including candidate generation, scoring and table access.

What was checked

TournamentImplementationResearch.lean combines 131 research modules and
imports only Mathlib. VerifyImplementation.lean imports that single file,
assigns the solution to the original theorem type, audits 452 distinct
declarations and executes concrete tests. Both Lean processes exited 0.
All reported axioms belong to the standard set propext, Classical.choice
and Quot.sound. The final theorem uses exactly those three. The build log
also records non-fatal simplifier warnings.

Five concrete tests stepped the actual machine from its input configuration
through halt, checking the final contents of all 162 stacks. These tests
use raw natural header fields with denominator zero, outside the domain
of positive rational tolerances. In the order printed in verification.log:

    graph          (a,b)    transitions    output ranks
    empty          (0,0)            296    []
    singleton      (1,0)          1,017    [0]
    forward pair   (0,0)          3,865    [0,1]
    reverse pair   (1,0)          3,908    [1,0]
    directed cycle (2,0)         15,040    [0,1,2]

On the cycle, the high-level answer for legal ε=100000 has ranks [2,0,1];
both rankings have cost one. A separate interpreter test uses an actual
encoded input with ε=1 and zero vertices. It executes 2,000 transitions
and verifies that the machine is still in the prelude. At this tolerance
the dense denominator alone occupies 28,000,000,000 unary symbols when
materialized. Complete execution and its output on every legal input are
established by the kernel-checked theorem. The legal-input interpreter
test covers that prefix only.

Release status

This is a locally verified research snapshot. The assembled Lean source
is 1,375,682 bytes. The external proof-submission limit is 512 KiB
(524,288 bytes). A formal proof submission under that limit is pending.

Reproduction

Use Lean 4.33.1 and the Mathlib revision in the Lake manifest of
google-deepmind/formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. With that checkout and its
pinned dependencies built, the following POSIX-shell commands run both
checks. Start in the research repository, with the pinned checkout in a
subdirectory named formal-conjectures. Use a writable working copy of the
snapshot so Lean can place the compiled object beside the sources.

    snapshot=$(cd research/ptas-implementation-20261202 && pwd)
    cd formal-conjectures
    lake env sh -eu -c '
      snapshot=$1
      export LEAN_PATH="$snapshot${LEAN_PATH:+:$LEAN_PATH}"
      lean --version
      lean -R "$snapshot" -o "$snapshot/TournamentImplementationResearch.olean" "$snapshot/TournamentImplementationResearch.lean"
      lean -R "$snapshot" "$snapshot/VerifyImplementation.lean"
    ' sh "$snapshot"

build.log and verification.log record the source build and independent
checker runs. source-sha256.json lists SHA-256 digests for the 131 source
modules, assembled source and checker. The assembled source and checker
can be verified directly against this manifest.

Credits

The original challenge supplies Input, Tolerance, IsTournament, cost and
the binary encodings. The mathematical section of csjune's R1 reduction
through interval_dp_approx_bound credits @anywheredoor's notes 793772 and
794354. lozeio supplied the indegree-order and local-search preprocessor
in team notes 907590, 907592 and 907593. Claire Mathieu and Warren Schudy
developed the interval analysis. Don Coppersmith, Lisa Fleischer and Atri
Rudra proved the indegree approximation bound. The additive algorithm,
interval programs, list adapters and finite-machine proofs were developed
in the Kirima-sharo research workspace. The repository's Apache-2.0
license applies.

Pinned R1 source
https://github.com/csjune/open-math-agents/blob/cd5137adb527f566af53f0f38a92c8bdf50ca0d7/reductions/opg-ptas-for-feedback-arc-set-in-tournaments.R1.lean
