# The Nonarchimedean Scottish Book in Lean

## [Read the paper](https://cbirkbeck.github.io/NonarchimedeanScottishBook/)

The interactive Paper Forge edition explains the results and shows the Lean statement beside each theorem.

## About

Solutions and partial results for problems from [Kedlaya’s Nonarchimedean Scottish Book](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book), proved in Lean 4 with [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib.

## Browse by question

We contribute to **26 questions** left open in the [Book’s November 2023 revision](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book&oldid=3569), either as posed or in a follow-up raised there. Each number links to a proof guide and the last column to the Lean code. Entries beginning “Partial” do not settle the question.

| No. | Question | Our contribution | Lean proof |
| ---: | --- | --- | --- |
| [1](LocalPerfectoid/Questions/Q01/README.md) | Can a uniform Banach field be given a multiplicative norm? | Yes, with the same topology and completeness. | [Lean](LocalPerfectoid/Questions/Q01/UniformHuber.lean) |
| [2](LocalPerfectoid/Questions/Q02/README.md) | Must a stably uniform sheafy presentation of a perfectoid space be perfectoid? | No. For every prime we construct a nonperfectoid domain over $\mathbf C_p$ covered by two perfectoid charts. | [Lean](LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean) |
| [5](LocalPerfectoid/Questions/Q05/README.md) | Does completed Witt scalar extension preserve stable uniformity? | No, at every prime with complete inputs. | [Lean](LocalPerfectoid/Questions/Q05/FiveMain.lean) |
| [7](LocalPerfectoid/Questions/Q07/README.md) | Is every uniform strongly noetherian Tate domain stably uniform? | No, already in characteristic two. The example is sheafy with a noetherian ring of definition and acquires nonzero nilpotents on a rational chart. Birkbeck and Torzewski had settled the question without the noetherian condition. | [Lean](LocalPerfectoid/Questions/Q37/NonreducedCut.lean) |
| [9](LocalPerfectoid/Questions/Q09/README.md) | Does stable uniformity ascend through finite étale maps? | Yes for analytic bases, in particular for Tate rings. It fails for general Huber pairs. Faithfully flat finite étale descent holds for all Huber pairs. | [Ascent](LocalPerfectoid/Questions/Q09/AnalyticAscent.lean) · [Counterexample](LocalPerfectoid/Questions/Q09/NineMain.lean) |
| [11](LocalPerfectoid/Questions/Q11/README.md) | Do rigid open immersions survive scalar extension? | No, even between separated spaces. | [Lean](LocalPerfectoid/Questions/Q11/RigidExtension.lean) |
| [15](LocalPerfectoid/Questions/Q15/README.md) | When is $W(V)$ coherent for a perfect valuation ring $V$ of characteristic $p$? | Exactly when the value group is $\mathbf R$ and the completed fraction field is spherically complete, if $V$ is not a field. Wang (2026) settled complete fraction fields and we extend this to incomplete ones. | [Lean](LocalPerfectoid/Questions/Q15/Classification.lean) |
| [16](LocalPerfectoid/Questions/Q16/README.md) | When do finite group quotients of diamonds exist? | Partial. For every prime a group of order two can act so that no categorical quotient exists, or so that one exists although the sheaf quotient is not a diamond. These diamonds are not quasi-separated. For general actions we only restate the definition on charts. | [Examples](LocalPerfectoid/Questions/Q16/ActualAction.lean) · [Charts](LocalPerfectoid/Questions/Q16/PerfQuotient.lean) |
| [18](LocalPerfectoid/Questions/Q18/README.md) | When is the completed frame tower of a local system perfectoid? | Partial. A trace test on the finite stages decides this, and the tower is reconstructed from the local system over connected complete Hausdorff Tate bases. There is no criterion in terms of the local system itself. | [Frames](LocalPerfectoid/Questions/Q18/PairFrames.lean) · [Trace](LocalPerfectoid/Questions/Q18/PlusTrace.lean) |
| [20](LocalPerfectoid/Questions/Q20/README.md) | Is the completed Swan seminormalization perfectoid? | Yes for uniform completion over complete Hausdorff perfectoid Tate bases and $p$-adic completion over integral perfectoid bases. Ordinary module completion can fail in infinite degree. | [Tate](LocalPerfectoid/Questions/Q20/SwanGeneral.lean) · [Integral](LocalPerfectoid/Questions/Q20/Integral.lean) |
| [21](LocalPerfectoid/Questions/Q21/README.md) | Do perfectoid completed residue fields suffice for a finite étale tower? | No, over every perfectoid field of characteristic $p$. The limit is stably uniform and sheafy with perfectoid completed residue fields everywhere. Both the ring and the space fail to be perfectoid. | [Lean](LocalPerfectoid/Questions/Q21/Geometric.lean) |
| [22](LocalPerfectoid/Questions/Q22/README.md) | Does tilting preserve and reflect module finiteness? | Yes for perfectoid Tate rings and integral perfectoid rings. In the integral case even generator bounds agree. | [Tate](LocalPerfectoid/Questions/Q22/FinitePreservation.lean) · [Integral](LocalPerfectoid/Questions/Q22/Integral.lean) |
| [23](LocalPerfectoid/Questions/Q23/README.md) | Can an automorphism move the parameter outside the completed tame field? | Yes. Its image can even be transcendental over that field. | [Lean](LocalPerfectoid/Questions/Q23/Solution.lean) |
| [25](LocalPerfectoid/Questions/Q25/README.md) | When does iteration of a finite self-map give a perfectoid tilde-limit? | For strict affinoids over a perfectoid field, exactly when every element of the canonical reduction becomes a $p$-th power after some iterate of the reduced map. One explicit iterate decides this. For general analytic spaces we only have a test on the finite stages. | [Affinoid](LocalPerfectoid/Questions/Q25/GaussStability.lean) · [General](LocalPerfectoid/Questions/Q25/RationalEventual.lean) |
| [26](LocalPerfectoid/Questions/Q26/README.md) | Does cohomological acyclicity force a perfectoid space to be affinoid? | No. On one quasicompact nonaffinoid example every quasi-coherent analytic module is flasque. The example is open in $\mathrm{Spa}(K,K^+)$ for a perfectoid field $K$. It has one rank-one point and constant structure sheaf, so the failure comes from the higher-rank points. | [Lean](LocalPerfectoid/Questions/Q26/TwentySixMain.lean) |
| [27](LocalPerfectoid/Questions/Q27/README.md) | Does seminormality guarantee a topologically nilpotent unit killing integral $H^1$? | No. We construct a seminormal stably uniform Tate algebra with unbounded torsion. | [Lean](LocalPerfectoid/Questions/Q27/Solution.lean) |
| [28](LocalPerfectoid/Questions/Q28/README.md) | Can a strict injective multiplier vanish on a nonempty rational open? | Yes, even an isometric multiplier on a perfectoid domain. | [Lean](LocalPerfectoid/Questions/Q28/Solution.lean) |
| [30](LocalPerfectoid/Questions/Q30/README.md) | Are analytic stalks of strongly noetherian Tate rings noetherian? | No. In every prime characteristic a one-dimensional nonuniform domain has a nonnoetherian stalk at a rank-one point. A uniform domain in characteristic two also has one, but its strong noetherianity is argued only in the [notes](notes/Problem30Uniform.md), not in Lean. | [Example](LocalPerfectoid/Questions/Q30/Solution.lean) · [Uniform](LocalPerfectoid/Questions/Q30/UniformExample.lean) |
| [32](LocalPerfectoid/Questions/Q32/README.md) | Is completed affinoid scalar extension of a perfectoid algebra sheafy? | Yes at arbitrary positive polyradii, including nonreduced affinoids. | [Lean](LocalPerfectoid/Questions/Q32/AnyRadius.lean) |
| [33](LocalPerfectoid/Questions/Q33/README.md) | Is $W(R^+)$ sheafy for the $(p,[x])$-adic topology? | Yes on the whole spectrum. Liu (2024) proved this for perfectoid pairs. We give a separate proof for every perfect ring of characteristic $p$ that is complete and separated for $(x)$. | [Lean](LocalPerfectoid/Questions/Q33/WittSheaf.lean) |
| [34](LocalPerfectoid/Questions/Q34/README.md) | Do a perfectoid base and perfectoid completed fibres force a uniform total space to be perfectoid? | No. For every odd prime a nonfinite affinoid map in characteristic $p$ gives a counterexample. | [Lean](LocalPerfectoid/Questions/Q34/FiniteAdicFibres.lean) |
| [35](LocalPerfectoid/Questions/Q35/README.md) | Can a stably uniform replacement preserve the spectrum and completed residue fields? | No, even starting with a complete uniform Tate pair. | [Lean](LocalPerfectoid/Questions/Q35/Problem35.lean) |
| [36](LocalPerfectoid/Questions/Q36/README.md) | Which endomorphisms of the completed algebraic closure of $\mathbf F_p((t))$ are automorphisms? | Exact tests for continuous and abstract maps. The parameter alone cannot decide the abstract case. | [Lean](LocalPerfectoid/Questions/Q36/Solution.lean) |
| [37](LocalPerfectoid/Questions/Q37/README.md) | Does excellence pass to a one-variable Tate algebra? | No. An excellent strongly noetherian Tate ring whose underlying ring is a field of characteristic two, with nonuniform topology, gives a counterexample. We also prove that finite Frobenius passes to Tate algebras in any number of variables, and a derivative test used in the [notes](notes/NoetherianVariants.md#horizontal-primes-in-problem-37) for further positive cases. The general case with a noetherian ring of definition remains open. | [Example](LocalPerfectoid/Questions/Q37/ThirtySeven.lean) · [Frobenius](LocalPerfectoid/Questions/Q37/FiniteFrobenius.lean) · [Primes](LocalPerfectoid/Questions/Q37/Horizontal.lean) |
| [39](LocalPerfectoid/Questions/Q39/README.md) | Can the abstract affinoid ring detect bounded integral cohomology in higher degrees? | Partial. It is detected by explicit equations in a subring determined by the abstract ring, but these equations express Čech cohomology. We have no structural condition like seminormality in degree one. | [Lean](LocalPerfectoid/Questions/Q39/Solution.lean) |
| [40](LocalPerfectoid/Questions/Q40/README.md) | Do perfectoid tilde-limits on all completed fibres suffice globally? | No, for every odd prime, by the constant tower on the example in 34. We also give sufficient conditions for smooth and nodal towers and for Laurent expansions. The [notes](notes/Problem40GoodReduction.md#the-multiplication-tower-of-an-elliptic-scheme) apply such results to multiplication by $p$ on elliptic schemes, but the geometric steps are not in Lean. Higher-dimensional families of abelian varieties remain open. | [Counterexample](LocalPerfectoid/Questions/Q40/AdicTowerResults.lean) · [Smooth](LocalPerfectoid/Questions/Q40/SmoothLimit.lean) · [Nodes](LocalPerfectoid/Questions/Q40/NodalLimit.lean) · [Laurent](LocalPerfectoid/Questions/Q40/Supported.lean) |

## More

- [All forty questions](LocalPerfectoid/Questions/README.md): each problem as posed, what was known before and what is proved here.
- [Statement review](STATEMENTS.md): the hypotheses and scope of each theorem, compared with the Book.
- [Theorem catalogue](CATALOGUE.md): further results, alternative proofs and verification records.

## Build

You need Git, Python 3 and Lean via elan. The first command fetches the pinned dependencies. The second builds the library and checks that every proof uses only `propext`, `Classical.choice` and `Quot.sound`. It also runs [NonVacuity.lean](NonVacuity.lean), which applies the theorems to concrete rings to show that their hypotheses can be satisfied and that the criteria give both answers.

```bash
bash prepare.sh
bash verify.sh
```

The Birkbeck–Torzewski examples for Question 7 are a [separate pinned project](LocalPerfectoid/Questions/Q07/README.md), not covered by this build.

Parts of [NilSheafyExact.lean](LocalPerfectoid/Questions/Q32/NilSheafyExact.lean) and [NilSheafyTransfer.lean](LocalPerfectoid/Questions/Q32/NilSheafyTransfer.lean) are adapted from Tau Ceti and keep their notices. See [LICENSE-TauCeti](LICENSE-TauCeti).
