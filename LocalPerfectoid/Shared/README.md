# Shared proof infrastructure

This directory contains the original modules required by more than one implemented question, together with definition-only modules extracted to make challenge targets available independently of their final proofs. The reorganization moves code rather than duplicating it.

The [question index](../Questions/README.md) is the reader-facing starting point. Each implemented question has an explicit `Challenge.lean`, a `Solution.lean` comparison, and its question-specific proof modules. A question with wholly shared proof code still has its own challenge and solution entry points.

The [layout manifest](../../layout-manifest.json) records every original path, its new path, and the exact declaration spans extracted into definition modules. Existing namespaces, theorem names and proof bodies are retained. In particular, `Shared/Solution.lean` is the original shared Problem 2 proof, not one of the new question solution wrappers. It can legitimately occur among prerequisites for a different question.

Run `python3 scripts/check_layout.py --check-relocation` from the repository root to verify the source-preservation mapping against the original commit. This static comparison does not replace the Lean build or the module-origin axiom audit.
