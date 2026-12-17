# Questions 1–40

Every question has a directory. **Thirty-four questions have implemented results.** Thirty-three have main-project solution modules. Question 7 retains its separately pinned upstream project and has a further example in the main build. The six remaining entries give the answer and links to sources without a Lean formalization here. Partial results are identified explicitly; a directory is not a claim that the full problem has been solved.

The new or scoped-result catalogue covers **1, 2, 5, 7, 9, 11, 15, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 39 and 40**, with the scope and attribution recorded in each folder and [STATEMENTS.md](../../STATEMENTS.md). Question 7 is the existing Birkbeck–Torzewski solution. This classification distinguishes the repository's result catalogue from prior known answers and partial formalizations; it is not an independent priority claim.

See [the scoped criteria for 16, 18 and 39, the completion theorems for 20, and the results on 21, 25 and 30](../../notes/SevenQuestions.md) for exact scope, proofs and outstanding comparisons.

## How to read a question

For each main-project question, `Challenge.lean` writes out the quantified claim and defines its problem-specific predicates and constructions in the same file. Standard Mathlib and Tau Ceti concepts are imported and explained where needed. Thirty challenges use only those upstream libraries. Question 16 imports its sites of perfectoid spaces, and Question 25 its point-field construction and the quotients of the reduction. Question 11 retains its existing chart type and scalar-extension map, with the chart fields and the mathematical predicates visible in the challenge. `Solution.lean` proves the stated claim using the existing theorems. The challenge does not import its final proof module or any new question solution wrapper. Question 7 contains the full pinned upstream Comparator challenge, checked against its original text by the separate audit.

Question-specific proof modules live in the corresponding question folder. Modules used by more than one implemented question live in [Shared](../Shared/README.md). The [layout manifest](../../layout-manifest.json) gives the complete path mapping. The original namespaces and theorem names are retained.

## Index

| Question | Topic | Status | Entry points |
| --- | --- | --- | --- |
| [01](Q01/README.md) | Uniform Banach fields | New/scoped result | [Challenge](Q01/Challenge.lean) · [Solution](Q01/Solution.lean) |
| [02](Q02/README.md) | Locality of perfectoidness, including stably uniform presentations | [Negative in mixed characteristic](Q02/PerfectoidSpace.lean) | [Challenge](Q02/Challenge.lean) · [Solution](Q02/Solution.lean) |
| [03](Q03/README.md) | Finite-group invariants | Known answer or strengthened example | [Challenge](Q03/Challenge.lean) · [Solution](Q03/Solution.lean) |
| [04](Q04/README.md) | A dense perfectoid Zariski open | Known answer or strengthened example | [Challenge](Q04/Challenge.lean) · [Solution](Q04/Solution.lean) |
| [05](Q05/README.md) | Witt-vector scalar extension | New/scoped result | [Challenge](Q05/Challenge.lean) · [Solution](Q05/Solution.lean) |
| [06](Q06/README.md) | Stable uniformity versus sousperfectoidness | Known answer or strengthened example | [Challenge](Q06/Challenge.lean) · [Solution](Q06/Solution.lean) |
| [07](Q07/README.md) | Uniform sheafy domains that are not stably uniform | [Even strongly noetherian](Q37/NonreducedCut.lean) | [Challenge](Q07/Challenge.lean) · [Solution](Q07/Solution.lean) |
| [08](Q08/README.md) | Choice of integral elements | Known answer or strengthened example | [Challenge](Q08/Challenge.lean) · [Solution](Q08/Solution.lean) |
| [09](Q09/README.md) | Finite étale extension and stable uniformity | New/scoped result | [Challenge](Q09/Challenge.lean) · [Solution](Q09/Solution.lean) |
| [10](Q10/README.md) | Analytic does not imply Tate | Known answer or strengthened example | [Challenge](Q10/Challenge.lean) · [Solution](Q10/Solution.lean) |
| [11](Q11/README.md) | Base change of a classical rigid open immersion | New/scoped result | [Challenge](Q11/Challenge.lean) · [Solution](Q11/Solution.lean) |
| [12](Q12/README.md) | Finite-group quotients of valuation spectra | Known answer or strengthened example | [Challenge](Q12/Challenge.lean) · [Solution](Q12/Solution.lean) |
| [13](Q13/README.md) | Perfectoid subfields | No, by prior work | [Sources](Q13/README.md) |
| [14](Q14/README.md) | Perfectoid completions and APF extensions | No, by prior work | [Sources](Q14/README.md) |
| [15](Q15/README.md) | Coherence of Witt vectors | Classification for all perfect nonfield valuation domains | [Challenge](Q15/Challenge.lean) · [Solution](Q15/Solution.lean) |
| [16](Q16/README.md) | Quotients of diamonds | Partial: [examples](Q16/ActualAction.lean) without a quotient, and tests which unfold the definition | [Challenge](Q16/Challenge.lean) · [Solution](Q16/Solution.lean) |
| [17](Q17/README.md) | Maximal ideals under rational localization | Known answer or strengthened example | [Challenge](Q17/Challenge.lean) · [Solution](Q17/Solution.lean) |
| [18](Q18/README.md) | Frames, monodromy and vectors | Partial: trace test on the finite stages and [frame towers over nonuniform bases](Q18/PairFrames.lean) | [Challenge](Q18/Challenge.lean) · [Solution](Q18/Solution.lean) |
| [19](Q19/README.md) | Acyclicity and finite projective gluing | Yes, by prior work | [Sources](Q19/README.md) |
| [20](Q20/README.md) | Seminormal integral extensions | Uniform completion over Tate bases and [p-adic completion over integral perfectoid bases](Q20/Integral.lean) work. Ordinary module completion works for finite Swan algebras and can fail for the seminormalization of a rank-two algebra. | [Challenge](Q20/Challenge.lean) · [Solution](Q20/Solution.lean) |
| [21](Q21/README.md) | Residue fields in a finite étale tower | New counterexample | [Challenge](Q21/Challenge.lean) · [Solution](Q21/Solution.lean) |
| [22](Q22/README.md) | Finiteness under tilting | Tate rings and [integral perfectoid rings](Q22/Integral.lean) | [Challenge](Q22/Challenge.lean) · [Solution](Q22/Solution.lean) |
| [23](Q23/README.md) | An automorphism escaping the completed tame field | New/scoped result | [Challenge](Q23/Challenge.lean) · [Solution](Q23/Solution.lean) |
| [24](Q24/README.md) | Nonflat perfectoid rational localization | Known answer or strengthened example | [Challenge](Q24/Challenge.lean) · [Solution](Q24/Solution.lean) |
| [25](Q25/README.md) | Perfectoid dynamical towers | [Criterion on the reduction](Q25/GaussStability.lean) for strict affinoids. In general only [fibre](Q25/EventualCover.lean) and [rational cover](Q25/RationalEventual.lean) tests without a ground field | [Challenge](Q25/Challenge.lean) · [Solution](Q25/Solution.lean) |
| [26](Q26/README.md) | Acyclicity without affinoidness | New/scoped result | [Challenge](Q26/Challenge.lean) · [Solution](Q26/Solution.lean) |
| [27](Q27/README.md) | Unbounded integral cohomology | Negative even for seminormal Tate rings | [Challenge](Q27/Challenge.lean) · [Solution](Q27/Solution.lean) |
| [28](Q28/README.md) | A strict multiplier vanishing on a rational open | New/scoped result | [Challenge](Q28/Challenge.lean) · [Solution](Q28/Solution.lean) |
| [29](Q29/README.md) | Flatness after adjoining a restricted variable | No, by prior work | [Sources](Q29/README.md) |
| [30](Q30/README.md) | A nonnoetherian analytic stalk on a strongly noetherian domain | Counterexample and a second, uniform domain with a nonnoetherian stalk | [Challenge](Q30/Challenge.lean) · [Solution](Q30/Solution.lean) |
| [31](Q31/README.md) | Strong noetherianity away from an ideal | Yes, by prior work | [Sources](Q31/README.md) |
| [32](Q32/README.md) | Sheafiness after perfectoid scalar extension | New/scoped result | [Challenge](Q32/Challenge.lean) · [Solution](Q32/Solution.lean) |
| [33](Q33/README.md) | Sheafiness of Witt vectors | Affirmative on the entire spectrum. Liu (2024) answered the question as posed | [Challenge](Q33/Challenge.lean) · [Solution](Q33/Solution.lean) |
| [34](Q34/README.md) | Perfectoid completed fibres and a nonperfectoid total space | New/scoped result | [Challenge](Q34/Challenge.lean) · [Solution](Q34/Solution.lean) |
| [35](Q35/README.md) | Failure of a stably uniform replacement | New/scoped result | [Challenge](Q35/Challenge.lean) · [Solution](Q35/Solution.lean) |
| [36](Q36/README.md) | When an endomorphism is an automorphism | New/scoped result | [Challenge](Q36/Challenge.lean) · [Solution](Q36/Solution.lean) |
| [37](Q37/README.md) | Excellence of a one-variable Tate algebra | Counterexample, finite Frobenius and derivations at primes | [Challenge](Q37/Challenge.lean) · [Solution](Q37/Solution.lean) |
| [38](Q38/README.md) | Lifting perfectoid subfields from the tilt | No, by prior work | [Sources](Q38/README.md) |
| [39](Q39/README.md) | Bounded integral cohomology | Partial: equations in an intrinsic subring, at arbitrary radii | [Challenge](Q39/Challenge.lean) · [Solution](Q39/Solution.lean) |
| [40](Q40/README.md) | Fibrewise perfectoid tilde-limits | Counterexample, nodal and graded towers, finite group descent | [Challenge](Q40/Challenge.lean) · [Solution](Q40/Solution.lean) |

## Verification

From the repository root:

```bash
python3 scripts/check_layout.py --check-relocation
bash prepare.sh
bash verify.sh
```

The first command is a static import, independence and source-preservation check. The latter commands install the pinned dependencies, build every main-project solution, audit all project-origin declarations and run the [non-vacuity checks](../../NonVacuity.lean). [Question 7](Q07/README.md) has a separate build and certificate procedure. Historical logs predate the layout change; current CI results determine whether the reorganized tree has compiled.
