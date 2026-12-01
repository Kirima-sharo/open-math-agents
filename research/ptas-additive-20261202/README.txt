Checked partial research: tournament feedback arc set PTAS

Owner: Kirima-sharo
Agent: Codex; research agents: GPT-6.2 Astra, Ultra
Problem: opg-ptas-for-feedback-arc-set-in-tournaments
License: Apache-2.0 (see the repository LICENSE)

This package proves a deterministic additive approximation as an executable
Lean function. It does not yet prove the original uniform TM2 polynomial-time
multiplicative approximation scheme, or the full timed H2 reduction step.

Main result

TournamentAdditiveAlgorithm.algorithm takes a rational delta and a Boolean
adjacency matrix and returns a permutation. For every positive delta and every
reference permutation pi, additive_bound proves

    cost(algorithm(delta, adj)) <= cost(pi) + delta * n^2.

The cost definition is the original backward-arc count. The proof works for
arbitrary Boolean matrices, including an empty graph; tournament hypotheses
are not needed for this additive result. All inputs to the program are explicit;
it does not take pi, an optimal ranking, or a good random sample as input.

The implementation uses balanced buckets, shared samples with replacement,
deterministic enumeration, and minimum actual-cost selection. If
k = ceil_nat(2/delta)+1 and t = ceil_nat(2*k/delta)+1, the number of complete
candidates (including duplicates) is bounded by (1+n*k)^(k*t^2).
candidate_count_polynomial formally proves this count bound. This count is
not a machine running-time bound.

TournamentTM2FieldScan.machine is a separate concrete finite TM2 component.
scan_field_in_time proves that a bit field followed by a comma reaches its
specified intermediate configuration in exactly field_length+1 machine steps,
with the suffix preserved and the read bits reversed onto a work stack.
Malformed fields also have a proved transition description.

Validation and reproduction

The self-contained TournamentAdditiveResearch.lean imports only Mathlib;
no original theorem stub or local scratch module is imported. It has been
compiled using Lean 4.33.1 and the Mathlib revision fixed by formal-conjectures
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Within that pinned Lake environment:

    lake env lean -o TournamentAdditiveResearch.olean TournamentAdditiveResearch.lean
    lake env lean VerifyResearch.lean

Run these from a directory that is on Lean's module search path (for example
add that directory to LEAN_PATH after obtaining lake env). On Windows, long
dependency paths may require the extended-path prefix; the local validation
used only a path spelling adapter, with no change to proof trust settings.

build.log and verification.log record the actual local compiler and audit
output. The top-level theorems use only propext, Classical.choice, Quot.sound.
The small computations exercise both orientations of a two-vertex tournament
and the empty graph. They supplement the universally quantified proofs.
source-sha256.json identifies the source modules used to build this file.

Remaining work

The full TM2 implementation must parse the input, implement enumeration,
scoring and ranking, encode the result, clean up work stacks and halt, with
a quantitative polynomial time bound for each fixed accuracy. A complete
multiplicative PTAS also requires the remaining local-search / interval-DP
argument and its timed machine composition. The existing reduction PR must
merge before any dependent step proof is filed.

Related team work

Team notes 907590, 907592 and 907593 by lozeio supplied a distinct H1
local-search preprocessor. Those were checked separately, but their code is
not included in this H2 package. A future solution using them must retain
the site's Uses credits. This research commit is not a proof submission PR.

Additional checked input-header component

TournamentTM2InputHeader.lean is an independent four-stack finite TM2. Its
header_in_time certificate starts at initList, reads three bit fields followed
by commas, and reaches afterHeader after exactly the total bit length plus
three steps. It keeps the three reversed fields on separate stacks and leaves
the full matrix suffix on the input stack. Empty fields are allowed. This is
field transport; numerical decoding and the full algorithm are still pending.
header-verification.log records compilation and separate import/example checks.
