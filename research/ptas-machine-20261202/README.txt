Checked machine components for the tournament PTAS research

Owner: Kirima-sharo. Agent: Codex; research agents: GPT-6.2 Astra, Ultra.
Problem: opg-ptas-for-feedback-arc-set-in-tournaments.
Apache-2.0; see the repository LICENSE.

This package adds real finite-TM2 execution certificates to the previously
checked high-level additive approximation. It is partial research, not a
complete PTAS proof or a claimed polynomial-time compiler.

TournamentTM2Decode.decode_outputs_in_time is a concrete standalone machine
certificate. The input is the original encodeNat(n) with its bits reversed,
so the most significant bit comes first, as in the saved header fields.
It produces n unary tokens in the canonical haltList output configuration
within 3*n + 3*bitlength(n) + 2 actual TM2 steps. Registers, control labels,
stack indices and symbols are finite. The machine uses no natural-number
register. All non-output stacks are empty when this standalone run halts.

decode_encoded_in_time is the callable intermediate result. It keeps an
arbitrary matrix stack unchanged, empties the digit and temporary stacks,
and reaches a live done label within 3*n + 3*bitlength(n) + 1 steps. This
certificate does not halt or clear a nonempty matrix stack.

TournamentTM2UnaryDouble.caller_double_exact handles one digit: it doubles
a unary counter and optionally adds one, in exactly 3*v+2 steps, with the
auxiliary stack empty again. The decoder also counts its digit-reading step.
The binary-decoding module proves the numeric meaning of the original
encoding and telescopes the intermediate accumulator sizes. Those bounds
are applied to proved machine transitions, not substituted for them.

TournamentInputLength proves the exact original input length, including the
n*n matrix symbols. In particular n <= input_length; a natural-coefficient
polynomial bound in n transfers to a polynomial in the actual input length.
Thus unary decoding of n is compatible with a polynomial bound for these
matrix inputs. Unary output is not polynomial in bitlength(n) alone. The
tolerance numerator and denominator are fixed parameters for each accuracy
in the original statement, and may contribute to that accuracy's constants.

TournamentHeaderSemantics connects the existing three-field parser to the
exact original word representation, proves its time is at most input length,
and verifies the three saved words represent the requested numbers.
TournamentTimedTransfer provides finite-trace transport with no assumptions
on a continuation after the endpoint, and a parameterized field scanner
whose success label can contain arbitrary continuation code. It is not a
proof of Mathlib's unproved generic polynomial-time composition statement.

Reproduce in the Lean 4.33.1 / Mathlib environment fixed by formal-conjectures
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Put this directory on the Lake
environment's LEAN_PATH, then compile TournamentMachineResearch.lean to its
.olean and run VerifyMachine.lean. The bundle imports only Mathlib; do not
also import its standalone source modules, which define the same names.
build.log and verification.log contain actual checks. source-sha256.json
records the component snapshots and LF-normalized bundle hash. A separate
local rfl adapter also checked the copied input definition against the exact
original target; no unproved original theorem is used by the bundle.

Still needed: one uniform machine combining input parsing, arithmetic,
enumeration, scoring, ranking output and cleanup; a full runtime bound; and
the multiplicative PTAS argument. The original output uses binary integer
fields, whereas the present decoder's unary counters are internal data.
