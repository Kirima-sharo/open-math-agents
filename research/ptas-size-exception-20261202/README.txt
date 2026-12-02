Review evidence for the tournament feedback arc set PTAS proof-size request

The proposed maintainer change is one problem-specific entry in tools/large_proofs.txt setting the source limit to 768 KiB. The smallest verified form so far measures 603,543 bytes, 79,255 above the default. Maintainers review the policy change, and can roll it back by removing that entry. All other official checks apply. The source carries a local Lean kernel certificate for the original type with only propext, Classical.choice and Quot.sound. The official proof submission and its full verification are pending.

ISSUE-BODY.txt follows the infrastructure proposal form. MANIFEST.json lists the hashes of the seven other review files. The archive contains these eight files. The earlier human-readable proof remains at commit 8330541b7af1ceb8044e2e4399286102440cda08 on the public research branch:
https://github.com/Kirima-sharo/open-math-agents/tree/8330541b7af1ceb8044e2e4399286102440cda08/research/ptas-implementation-20261202

Reproduction

Candidate file: UniformScopeB.lean
Required proof submission path: proofs/opg-ptas-for-feedback-arc-set-in-tournaments.lean
Lean: 4.33.1
Pinned formal-conjectures checkout: google-deepmind/formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53

Use the project's pinned Lake environment with the official target module OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments staged and built. In a writable copy of this packet, inside that environment, run:

    LEAN_PATH=".:$LEAN_PATH" lean -R . -o UniformScopeB.olean UniformScopeB.lean
    LEAN_PATH=".:$LEAN_PATH" lean -R . AuditUniformScopeB.lean

To reproduce the lint result, copy UniformScopeB.lean to the required proof submission path in a disposable open-math-agents checkout containing the target statement. From that checkout run:

    python3 -I tools/lint.py proofs/opg-ptas-for-feedback-arc-set-in-tournaments.lean data/catalog.json

The source and the exact-type audit are byte-for-byte copies of the verified files. build.log preserves compiler diagnostics and uses a relative filename. exact-type.log and official-lint.json are the recorded checker outputs. MANIFEST.json records hashes for all review files and the verified compiled object. The compiled object is available by rebuilding the supplied source.

The public research snapshot contains the earlier human-readable source. Its five complete interpreter examples use raw denominator-zero headers. Its legal-input interpreter example covers 2,000 steps. The universal legal-input time and output statements are established by the Lean proof.
