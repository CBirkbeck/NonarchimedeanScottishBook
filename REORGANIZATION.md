# Question-oriented source layout

The [question index](LocalPerfectoid/Questions/README.md) provides a directory for
every question from 1 to 40. Thirty-four questions have implemented results.
Thirty-three use the parent Lean project and Question 7 preserves its independent
upstream project. Six README-only directories identify questions without
formalized challenge or solution files. The index distinguishes scoped new
results, known answers and partial results.

## What moved

The starting revision is
`a2363fa4ef848f9783896321d1ec950e2fd9a00f`. Its 353 original proof modules under
`LocalPerfectoid/` are relocated according to their dependency closures:

- Modules used by only one implemented question live under
  `LocalPerfectoid/Questions/QNN/`.
- Modules used by multiple questions live under `LocalPerfectoid/Shared/`.
- The former `Problem7/` integration, audit script and pinned gitlink live under
  `LocalPerfectoid/Questions/Q07/`. The upstream commit is unchanged.

The [layout manifest](layout-manifest.json) records all old and new paths and the
original commit. Existing namespaces and theorem names are unchanged. Imports
use the new paths. There are no duplicate copies of the proofs or compatibility
modules under the old flat paths.

Twenty-six public definitions or simple helper definitions have been moved
literally out of thirteen proof modules into corresponding `Definitions.lean`
modules. The original proof modules import these definitions. This permits the
new challenge targets to state the same predicates without importing their own
final proof. The relocation comparison removes the old heartbeat settings
from the baseline after extracting the definitions. It checks the remaining
non-import source, including the proof bodies, against the working tree.

## What a challenge means here

Each main-project `Challenge.lean` defines the proposition actually addressed by
that question's existing formalization. The quantified claim and its
problem-specific predicates are written out in that file, including the
constructions needed to interpret its hypotheses. These files contain no proof
placeholders or new axioms. Each `Solution.lean` imports the challenge and the
original proofs, then proves a named comparison in `ScottishBook.QuestionNN`.

The original targets keep their source hypotheses. Additional targets record extensions. For instance, Question 20 retains the characteristic-$p$ and split-equation statements alongside the general uniform completion theorem. Question 30 includes both the derivation criterion and an unconditional strongly noetherian example. The [statement review](STATEMENTS.md) explains the precise scope of each comparison.

Thirty-one main challenges import only Mathlib and Tau Ceti. Question 25 imports
its point-field construction. Question 11
retains the existing nominal chart type and its selected scalar-extension map;
the chart's fields are reproduced visibly, and all of its mathematical
predicates are defined in the challenge. Standard upstream notions such as
perfectoidness and the completed tensor product are named and explained where
used. Static dependency checking ensures that a challenge does not import its
corresponding final proof module or a new question solution wrapper. A source
readability guard also flags project predicates used without a visible local
definition; Lean elaboration remains the check of the actual proposition.

Question 7 is separate: its visible `Challenge.lean` contains the complete
pinned upstream definitions and challenge templates, with a provenance header.
Its audit checks that the copied text is byte-for-byte identical to the pinned
upstream file. The templates deliberately use the placeholders required by
Comparator. The parent aggregate excludes the entire Q07 directory. Use the
[Question 7 instructions](LocalPerfectoid/Questions/Q07/README.md) to certify the
pinned project under Lean 4.33.0.

## Build and verification

`LocalPerfectoid.lean` imports all 32 main question solutions, which also import
their challenges and all original main-project proof modules. The existing
module-origin audit therefore covers the newly added comparison declarations as
well as the relocated proofs, regardless of their namespaces.

From the repository root:

```bash
python3 scripts/check_layout.py --check-relocation
bash prepare.sh
bash verify.sh
```

The first command checks imports, module-format compatibility, cycles,
aggregate coverage, challenge dependency separation, targets and comparison
names. It rejects heartbeat overrides in the main Lean project, the axiom
audit and the Lake configuration. It also compares the moved
source and extracted definitions with the original Git commit, and checks that
the historical logs are unchanged. A full Git checkout of the original revision
is required for this optional source-preservation mode. Without
`--check-relocation`, the script checks the current layout alone.

`verify.sh` performs the layout check, builds the main library, runs
`Audit.lean` and runs the checks on concrete rings in `NonVacuity.lean`. The [GitHub Actions workflow](.github/workflows/lean.yml) runs the
source-preservation check and a fresh pinned-toolchain build on pushes affecting
Lean source or its build configuration, and on manual dispatch. Documentation-only
commits do not restart this expensive build. Static checking does not establish
Lean elaboration: use the current workflow result to assess the reorganized source
tree. The existing verification logs remain historical records from before the
reorganization.

After a successful build, `bash replay.sh` replays the original thirteen root
groups and the added [question comparisons](questions.json). No fresh replay
result is inferred from the historical logs. Regenerate file digests after any
source change with `python3 scripts/update_checksums.py`.
