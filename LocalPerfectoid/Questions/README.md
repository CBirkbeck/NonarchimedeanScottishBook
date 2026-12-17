# Questions 1–40

Every question has a directory. **Thirty-four questions have implemented results.** Thirty-three have main-project solution modules. Question 7 retains its separately pinned upstream project and has a further example in the main build. The six remaining entries give the answer and links to sources without a Lean formalization here. Partial results are identified explicitly; a directory is not a claim that the full problem has been solved.

The new or scoped-result catalogue covers **1, 2, 5, 7, 9, 11, 15, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 39 and 40**, with the scope and attribution recorded in each folder and [STATEMENTS.md](../../STATEMENTS.md). Question 7 is the existing Birkbeck–Torzewski solution. This classification distinguishes the repository's result catalogue from prior known answers and partial formalizations; it is not an independent priority claim.

See [the scoped criteria for 16, 18 and 39, the completion theorems for 20, and the results on 21, 25 and 30](../../notes/SevenQuestions.md) for exact scope, proofs and outstanding comparisons.

## How to read a question

For each main-project question, `Challenge.lean` writes out the quantified claim and defines its problem-specific predicates and constructions in the same file. Standard Mathlib and Tau Ceti concepts are imported and explained where needed. Thirty challenges use only those upstream libraries. Question 16 imports its sites of perfectoid spaces, and Question 25 its point-field construction and the quotients of the reduction. Question 11 retains its existing chart type and scalar-extension map, with the chart fields and the mathematical predicates visible in the challenge. `Solution.lean` proves the stated claim using the existing theorems. The challenge does not import its final proof module or any new question solution wrapper. Question 7 contains the full pinned upstream Comparator challenge, checked against its original text by the separate audit.

Question-specific proof modules live in the corresponding question folder. Modules used by more than one implemented question live in [Shared](../Shared/README.md). The [layout manifest](../../layout-manifest.json) gives the complete path mapping. The original namespaces and theorem names are retained.

## Index

Each topic links to the [statement of the problem and what was known about it](#problem-statements-and-what-was-known).

| Question | Topic | Status | Entry points |
| --- | --- | --- | --- |
| [01](Q01/README.md) | [Uniform Banach fields](#problem-1) | New/scoped result | [Challenge](Q01/Challenge.lean) · [Solution](Q01/Solution.lean) |
| [02](Q02/README.md) | [Locality of perfectoidness, including stably uniform presentations](#problem-2) | [Negative in mixed characteristic](Q02/PerfectoidSpace.lean) | [Challenge](Q02/Challenge.lean) · [Solution](Q02/Solution.lean) |
| [03](Q03/README.md) | [Finite-group invariants](#problem-3) | Known answer or strengthened example | [Challenge](Q03/Challenge.lean) · [Solution](Q03/Solution.lean) |
| [04](Q04/README.md) | [A dense perfectoid Zariski open](#problem-4) | Known answer or strengthened example | [Challenge](Q04/Challenge.lean) · [Solution](Q04/Solution.lean) |
| [05](Q05/README.md) | [Witt-vector scalar extension](#problem-5) | New/scoped result | [Challenge](Q05/Challenge.lean) · [Solution](Q05/Solution.lean) |
| [06](Q06/README.md) | [Stable uniformity versus sousperfectoidness](#problem-6) | Known answer or strengthened example | [Challenge](Q06/Challenge.lean) · [Solution](Q06/Solution.lean) |
| [07](Q07/README.md) | [Uniform sheafy domains that are not stably uniform](#problem-7) | [Even strongly noetherian](Q37/NonreducedCut.lean) | [Challenge](Q07/Challenge.lean) · [Solution](Q07/Solution.lean) |
| [08](Q08/README.md) | [Choice of integral elements](#problem-8) | Known answer or strengthened example | [Challenge](Q08/Challenge.lean) · [Solution](Q08/Solution.lean) |
| [09](Q09/README.md) | [Finite étale extension and stable uniformity](#problem-9) | New/scoped result | [Challenge](Q09/Challenge.lean) · [Solution](Q09/Solution.lean) |
| [10](Q10/README.md) | [Analytic does not imply Tate](#problem-10) | Known answer or strengthened example | [Challenge](Q10/Challenge.lean) · [Solution](Q10/Solution.lean) |
| [11](Q11/README.md) | [Base change of a classical rigid open immersion](#problem-11) | New/scoped result | [Challenge](Q11/Challenge.lean) · [Solution](Q11/Solution.lean) |
| [12](Q12/README.md) | [Finite-group quotients of valuation spectra](#problem-12) | Known answer or strengthened example | [Challenge](Q12/Challenge.lean) · [Solution](Q12/Solution.lean) |
| [13](Q13/README.md) | [Perfectoid subfields](#problem-13) | No, by prior work | [Sources](Q13/README.md) |
| [14](Q14/README.md) | [Perfectoid completions and APF extensions](#problem-14) | No, by prior work | [Sources](Q14/README.md) |
| [15](Q15/README.md) | [Coherence of Witt vectors](#problem-15) | Classification for all perfect nonfield valuation domains | [Challenge](Q15/Challenge.lean) · [Solution](Q15/Solution.lean) |
| [16](Q16/README.md) | [Quotients of diamonds](#problem-16) | Partial: [examples](Q16/ActualAction.lean) without a quotient, and tests which unfold the definition | [Challenge](Q16/Challenge.lean) · [Solution](Q16/Solution.lean) |
| [17](Q17/README.md) | [Maximal ideals under rational localization](#problem-17) | Known answer or strengthened example | [Challenge](Q17/Challenge.lean) · [Solution](Q17/Solution.lean) |
| [18](Q18/README.md) | [Frames, monodromy and vectors](#problem-18) | Partial: trace test on the finite stages and [frame towers over nonuniform bases](Q18/PairFrames.lean) | [Challenge](Q18/Challenge.lean) · [Solution](Q18/Solution.lean) |
| [19](Q19/README.md) | [Acyclicity and finite projective gluing](#problem-19) | Yes, by prior work | [Sources](Q19/README.md) |
| [20](Q20/README.md) | [Seminormal integral extensions](#problem-20) | Uniform completion over Tate bases and [p-adic completion over integral perfectoid bases](Q20/Integral.lean) work. Ordinary module completion works for finite Swan algebras and can fail for the seminormalization of a rank-two algebra. | [Challenge](Q20/Challenge.lean) · [Solution](Q20/Solution.lean) |
| [21](Q21/README.md) | [Residue fields in a finite étale tower](#problem-21) | New counterexample | [Challenge](Q21/Challenge.lean) · [Solution](Q21/Solution.lean) |
| [22](Q22/README.md) | [Finiteness under tilting](#problem-22) | Tate rings and [integral perfectoid rings](Q22/Integral.lean) | [Challenge](Q22/Challenge.lean) · [Solution](Q22/Solution.lean) |
| [23](Q23/README.md) | [An automorphism escaping the completed tame field](#problem-23) | New/scoped result | [Challenge](Q23/Challenge.lean) · [Solution](Q23/Solution.lean) |
| [24](Q24/README.md) | [Nonflat perfectoid rational localization](#problem-24) | Known answer or strengthened example | [Challenge](Q24/Challenge.lean) · [Solution](Q24/Solution.lean) |
| [25](Q25/README.md) | [Perfectoid dynamical towers](#problem-25) | [Criterion on the reduction](Q25/GaussStability.lean) for strict affinoids. In general only [fibre](Q25/EventualCover.lean) and [rational cover](Q25/RationalEventual.lean) tests without a ground field | [Challenge](Q25/Challenge.lean) · [Solution](Q25/Solution.lean) |
| [26](Q26/README.md) | [Acyclicity without affinoidness](#problem-26) | New/scoped result | [Challenge](Q26/Challenge.lean) · [Solution](Q26/Solution.lean) |
| [27](Q27/README.md) | [Unbounded integral cohomology](#problem-27) | Negative even for seminormal Tate rings | [Challenge](Q27/Challenge.lean) · [Solution](Q27/Solution.lean) |
| [28](Q28/README.md) | [A strict multiplier vanishing on a rational open](#problem-28) | New/scoped result | [Challenge](Q28/Challenge.lean) · [Solution](Q28/Solution.lean) |
| [29](Q29/README.md) | [Flatness after adjoining a restricted variable](#problem-29) | No, by prior work | [Sources](Q29/README.md) |
| [30](Q30/README.md) | [A nonnoetherian analytic stalk on a strongly noetherian domain](#problem-30) | Counterexample and a uniform domain of dimension two with a nonnoetherian stalk | [Challenge](Q30/Challenge.lean) · [Solution](Q30/Solution.lean) |
| [31](Q31/README.md) | [Strong noetherianity away from an ideal](#problem-31) | Yes, by prior work | [Sources](Q31/README.md) |
| [32](Q32/README.md) | [Sheafiness after perfectoid scalar extension](#problem-32) | New/scoped result | [Challenge](Q32/Challenge.lean) · [Solution](Q32/Solution.lean) |
| [33](Q33/README.md) | [Sheafiness of Witt vectors](#problem-33) | Affirmative on the entire spectrum. Liu (2024) answered the question as posed | [Challenge](Q33/Challenge.lean) · [Solution](Q33/Solution.lean) |
| [34](Q34/README.md) | [Perfectoid completed fibres and a nonperfectoid total space](#problem-34) | New/scoped result | [Challenge](Q34/Challenge.lean) · [Solution](Q34/Solution.lean) |
| [35](Q35/README.md) | [Failure of a stably uniform replacement](#problem-35) | New/scoped result | [Challenge](Q35/Challenge.lean) · [Solution](Q35/Solution.lean) |
| [36](Q36/README.md) | [When an endomorphism is an automorphism](#problem-36) | New/scoped result | [Challenge](Q36/Challenge.lean) · [Solution](Q36/Solution.lean) |
| [37](Q37/README.md) | [Excellence of a one-variable Tate algebra](#problem-37) | Counterexample, finite Frobenius and the Jacobian rank bound | [Challenge](Q37/Challenge.lean) · [Solution](Q37/Solution.lean) |
| [38](Q38/README.md) | [Lifting perfectoid subfields from the tilt](#problem-38) | No, by prior work | [Sources](Q38/README.md) |
| [39](Q39/README.md) | [Bounded integral cohomology](#problem-39) | Partial: equations in an intrinsic subring, at arbitrary radii | [Challenge](Q39/Challenge.lean) · [Solution](Q39/Solution.lean) |
| [40](Q40/README.md) | [Fibrewise perfectoid tilde-limits](#problem-40) | Counterexample, prescribed split nodal towers, graded towers and finite group descent | [Challenge](Q40/Challenge.lean) · [Solution](Q40/Solution.lean) |

## Problem statements and what was known

The statements below follow [Kedlaya's list][list], lightly edited for notation; the list itself, last modified on 15 November 2023, is the authority. **Known** summarises the comments on the list and the papers we found, leaving out this project's own results and its source paper for Question 7. **Here** says what this repository adds; the formal scope is in the linked folder and in [STATEMENTS.md](../../STATEMENTS.md). Our literature search was in December 2026. It did not cover MathSciNet, zbMATH or unpublished work, so finding no earlier answer does not prove there is none.

### Problem 1

*Uniform Banach fields. Proposed by Kiran Kedlaya, 17 December 2015.*

**Statement.** Let $K$ be a commutative nonarchimedean Banach ring whose underlying ring is a field. Suppose $K$ is uniform, i.e. its norm is equivalent to a power-multiplicative norm. Is the topology on $K$ defined by some multiplicative norm?

**Known.** Yes for Banach algebras over a nonarchimedean field that is not discretely valued, so every perfectoid ring that is a field is a perfectoid field. The answer is no without uniformity. Both are in [Kedlaya's paper on Banach fields][KedBanach]. [Jiang's thesis][Jiang] describes what a counterexample would look like and leaves its existence open.

**Here.** Yes, with no assumption on a ground field. [Question 1](Q01/README.md)

### Problem 2

*Is perfectoidness local? Proposed by Kiran Kedlaya, 17 December 2015.*

**Statement.** Let $(A,A^+)$ be a Tate Huber pair such that $\mathrm{Spa}(A,A^+)$ is a perfectoid space for some prime $p$. Is $A$ necessarily perfectoid?

**Known.**
- No in general: [Buzzard–Verberkmoes][BV], Proposition 13. The list records the uniform and stably uniform cases as open in general.
- Yes if $A$ is sheafy of characteristic $p$: [Buzzard–Verberkmoes][BV], Corollary 10, and [Kedlaya–Liu I][KL1], Proposition 3.1.16.
- Yes if $(A,A^+)$ is sheafy and the tilt of the space is affinoid perfectoid: [Kedlaya–Liu II][KL2], Proposition 3.4.10.
- Yes if $\mathrm{Spa}(A,A^+)$ is an affinoid subdomain of an affinoid perfectoid space (Kedlaya's comment of 2020).
- [Hansen–Kedlaya][HK], Remark 3.19, call the locality of the perfectoid property an outstanding open problem.

**Here.** All cases are formalized, for every prime.
- Sheafy or stably uniform, characteristic $p$: yes.
- Sheafy or stably uniform, mixed characteristic: no. There is a complete stably uniform Tate domain $A$ over $\mathbf C_p$ such that $\mathrm{Spa}(A,A^\circ)$ is a perfectoid space but $A$ is not perfectoid.
- Uniform: no, in both characteristics. These examples are not sheafy.
- If $(A,A^+)$ has a finite rational cover with perfectoid completed localizations, then it is sheafy if and only if $A$ is stably uniform.

[Question 2](Q02/README.md)

### Problem 3

*Finite-group invariants. Proposed by David Hansen, 17 December 2015.*

**Statement.** Let $A$ be a perfectoid Tate ring with an action of a finite group $G$. Is the fixed subring $A^G$ perfectoid?

**Known.** Yes. The list credits the case over a perfectoid field to Shen, Proposition 2.5, and the general case to [Kedlaya–Liu II][KL2], Theorem 3.3.24.

**Here.** The known answer is formalized. [Question 3](Q03/README.md)

### Problem 4

*A dense perfectoid Zariski open. Proposed by David Hansen, 18 December 2015.*

**Statement.** Let $A$ be a sheafy Tate ring, and suppose some dense Zariski-open subset of some $\mathrm{Spa}(A,A^+)$ is a perfectoid space. Is $A$ perfectoid?

**Known.** Kedlaya proposed a counterexample in April 2016, for $p>2$: the ring $K\langle T^{1/p^\infty}\rangle[T^{1/2}]$. A further comment of December 2016 notes that it is stably uniform and that all its residue fields are perfectoid.

**Here.** An example in this spirit is formalized for every odd prime. [Question 4](Q04/README.md)

### Problem 5

*Witt-vector scalar extension. Proposed by David Hansen, 18 December 2015.*

**Statement.** Let $A$ be a stably uniform Tate ring over $\mathbf Q_p$, and let $R^+\subset R$ be a perfectoid Tate ring of characteristic $p$. Is $(W(R^+)\widehat\otimes A^\circ)[1/p]$ stably uniform, where the completion is $p$-adic?

**Known.** Yes when $A$ is finite étale over some $\mathbf Q_p\langle X_1,\ldots,X_n\rangle$ (Hansen's comment). We found no earlier answer to the general question.

**Here.** No, for every prime. [Question 5](Q05/README.md)

### Problem 6

*Stable uniformity versus sousperfectoidness. Proposed by David Hansen, 18 December 2015.*

**Statement.** A Tate ring $A$ is sousperfectoid if it has a continuous map to a perfectoid Tate ring $B$ that splits as a map of $A$-Banach modules. Is there a stably uniform Tate ring that is not sousperfectoid?

**Known.** Every sousperfectoid ring is stably uniform, hence sheafy. Kedlaya's comment notes that a sousperfectoid ring must be seminormal. The example proposed there for Problem 4 is stably uniform but not seminormal, so it already gives a positive answer.

**Here.** A stronger example, which excludes even splittings that are neither additive nor continuous. [Question 6](Q06/README.md)

### Problem 7

*Uniform sheafy rings. Proposed by Kiran Kedlaya, 18 December 2015.*

**Statement.** Let $(A,A^+)$ be a sheafy uniform Tate Huber pair. Is it necessarily stably uniform?

**Known.** The converse holds: stably uniform pairs are sheafy ([Buzzard–Verberkmoes][BV], [Mihara][Mihara]). The question comes from [Kedlaya–Liu I][KL1], Remark 2.8.11, and [Hansen–Kedlaya][HK], Remark 3.16, record it as unknown. A 2022 comment on the list says it was open even for strongly noetherian $A$.

**Here.** No, by [Birkbeck–Torzewski][BT], whose separate Lean project is included. We also answer the strongly noetherian case. In characteristic two a uniform sheafy Tate domain with a noetherian ring of definition acquires nilpotents on a rational subset. [Question 7](Q07/README.md)

### Problem 8

*Choice of integral elements. Proposed by Kiran Kedlaya, 18 December 2015.*

**Statement.** Let $(A,A^+)$ be a Huber pair. Is the property of being sheafy, or stably uniform, independent of the choice of $A^+$?

**Known.** Yes to both. The comments give arguments by Hansen (2015) for stable uniformity and by Gabber (2016) for sheafiness.

**Here.** The known answer is formalized. [Question 8](Q08/README.md)

### Problem 9

*Finite étale extensions. Proposed by Kiran Kedlaya, 18 December 2015.*

**Statement.** Let $(A,A^+)$ be a stably uniform Huber pair, and let $(A,A^+)\to(B,B^+)$ be finite étale. Is $(B,B^+)$ again stably uniform?

**Known.** Yes if $A$ is sousperfectoid, since $B$ is then sousperfectoid too. In general $B$ is uniform, but its stable uniformity is recorded as unknown in [Hansen–Kedlaya][HK], Definition 3.13.

**Here.** No for general Huber pairs, by an example which is not analytic. Yes when the base is analytic, in particular for Tate rings. Faithfully flat finite étale descent holds for all Huber pairs. [Question 9](Q09/README.md)

### Problem 10

*Analytic versus Tate. Proposed by Kiran Kedlaya, 18 December 2015.*

**Statement.** Let $(A,A^+)$ be a Huber pair such that $\mathrm{Spa}(A,A^+)$ is analytic, i.e. no point carries a trivial valuation. Is $A$ necessarily Tate?

**Known.** No. Kedlaya gave a counterexample in December 2016, a quotient of a weighted Tate algebra by the ideal $(ax+by-1)$; Gabber suggested essentially the same one. The spectrum is analytic exactly when the topologically nilpotent elements generate the unit ideal ([Kedlaya–Liu I][KL1], Remark 2.3.9).

**Here.** The known answer is formalized. [Question 10](Q10/README.md)

### Problem 11

*Base change of rigid open immersions. Proposed by Brian Conrad, 18 December 2015.*

**Statement.** Let $k'/k$ be an extension of fields complete for nontrivial nonarchimedean absolute values, and let $U\to X$ be an open immersion of separated rigid analytic spaces over $k$. Is its base extension to $k'$ also an open immersion?

**Known.** Yes for quasicompact immersions and for Zariski-open ones. The analogue for Berkovich or Huber spaces is immediate. In general the base extension is an injective local isomorphism. [Conrad][Conrad] leaves the general case open.

**Here.** No, already for separated rigid spaces. [Question 11](Q11/README.md)

### Problem 12

*Finite quotients of valuation spectra. Proposed by David Hansen, 20 December 2015.*

**Statement.** Let $A$ be a Tate ring with an action of a finite group $G$. Is the natural map $\mathrm{Cont}(A)/G\to\mathrm{Cont}(A^G)$ always a homeomorphism? Is the corresponding map for $\mathrm{Spa}(A,A^+)$?

**Known.** Yes to both, in full generality: Hansen, *Quotients of adic spaces by finite groups*, announced in a comment of 2016.

**Here.** The known answer is formalized. [Question 12](Q12/README.md)

### Problem 13

*Perfectoid subfields. Proposed by David Hansen, 20 December 2015.*

**Statement.** Let $A$ be a perfectoid Tate ring over $\mathbf Q_p$. Does $A$ contain a perfectoid field?

**Known.** No. A comment of October 2016 gives Gabber's counterexample, which adjoins $t^{1/p^n}$ and $p(1+t)^{1/p^n}$ to $\mathbf Z_p[t]$ for all $n$, completes, and inverts $p$. It contains no complete subfield larger than $\mathbf Q_p$. The comment also sketches a second approach.

**Here.** Not formalized.

### Problem 14

*Arithmetically profinite extensions. Proposed by Kiran Kedlaya, 26 December 2015.*

**Statement.** Let $K$ be an infinite algebraic extension of $\mathbf Q_p$. If $K$ is arithmetically profinite, then its completion is a perfectoid field. Does the converse hold?

**Known.** Gabber commented in 2016 that the completion of $K$ is perfectoid exactly when $K$ is deeply ramified in the sense of Coates–Greenberg. For how this compares with arithmetically profinite extensions, the comment refers to Fesenko, *On deeply ramified extensions*.

**Here.** Not formalized.

### Problem 15

*Coherence of Witt vectors. Proposed by Kiran Kedlaya, 29 December 2015.*

**Statement.** Let $R$ be a perfect valuation ring of characteristic $p$ which is not a field. Is $W(R)$ coherent?

**Known.** No whenever the value group of $R$ is not equal to $\mathbf R$, by [Kedlaya][KedAinf], Theorem 1.2. Kedlaya expects the answer to be no in all cases. [Wang][Wang], Theorem 1.1, settled the remaining case when the fraction field is complete: the ring is coherent exactly when this field is spherically complete.

**Here.** Yes exactly when the value group is $\mathbf R$ and the completion of the fraction field is spherically complete. This extends Wang's theorem to incomplete fraction fields. [Question 15](Q15/README.md)

### Problem 16

*Finite quotients of diamonds. Proposed by David Hansen, 5 January 2016.*

**Statement.** Let $X$ be a diamond with an action of a finite group $G$. Under what conditions is the quotient sheaf $X/G$ a diamond? Under what conditions does a categorical quotient exist?

**Known.** $X/G$ is a diamond if $G$ acts freely on geometric points. Hansen's comment on the list cites Proposition 4.3.2 of Weinstein, *Gal($\overline{\mathbf Q}_p/\mathbf Q_p$) as a geometric fundamental group*; the [arXiv version](https://arxiv.org/abs/1404.7192) has no result with this number. For separated algebraic spaces, a categorical quotient by a finite group always exists (Deligne).

**Here.** Partial. For every prime the group of order two can act faithfully on a diamond so that no categorical quotient exists, or so that one exists although the quotient sheaf is not a diamond. These diamonds are not quasi-separated. For general actions our criteria only unfold the definitions. [Question 16](Q16/README.md)

### Problem 17

*Maximal ideals under rational localization. Proposed by Kiran Kedlaya, from a suggestion of Peter Wear, 11 January 2016.*

**Statement.** Let $(A,A^+)\to(B,B^+)$ be a rational localization of adic Banach rings. Is the contraction of a maximal ideal of $B$ always a maximal ideal of $A$? What if $A$ is strongly noetherian, or perfectoid?

**Known.** No, even in both special cases. Gabber's comment of 2016 takes $A=\mathbf Z_p[[t]][1/p]$ and the localization $|t|\geq1$, then adjoins $p$-power roots of $p$ and $t$ for the perfectoid case.

**Here.** The known answer is formalized in both cases. [Question 17](Q17/README.md)

### Problem 18

*Perfectoid local systems. Proposed by Kiran Kedlaya, from a suggestion of Ruochuan Liu, 22 January 2016.*

**Statement.** Let $(A,A^+)$ be an adic affinoid algebra over $\mathbf Q_p$, and let $(B,B^+)$ be the total space of a $\mathbf Z_p$-local system $L$ over $\mathrm{Spa}(A,A^+)$. Under what conditions is $B$ perfectoid?

**Known.** If $A$ is a $p$-adic field, $B$ is perfectoid exactly when $L$ does not become trivial over the maximal unramified extension, by Sen's theorem. Kedlaya notes that the general case needs a more complicated criterion. Recent work relates perfectoidness to geometric Sen operators: [He][HeSen] shows that nonvanishing of these operators forces perfectoidness of stalks, and [Qiu–Yu][QiuYu] show that a perfectoid torsor need not have surjective Sen map.

**Here.** Partial. A trace test on the finite stages decides perfectoidness, and the tower is constructed from the local system over connected complete Hausdorff Tate bases. There is no criterion in terms of the local system itself. [Question 18](Q18/README.md)

### Problem 19

*Acyclicity and gluing without the Tate condition. Proposed by Kiran Kedlaya, 3 February 2016.*

**Statement.** Let $(A,A^+)$ be a Huber pair which is sheafy but not necessarily Tate. Is the structure sheaf acyclic? Does gluing hold for finite projective modules?

**Known.** Yes to both in the Tate case ([Kedlaya–Liu I][KL1]). [Kedlaya's 2017 lecture notes][KedAWS], Theorems 1.3.4 and 1.4.2, give both statements for analytic rings, using Gabber's method. A comment of October 2016 says that Gabber's notes indicate a positive answer to both questions as stated.

**Here.** Not formalized.

### Problem 20

*Seminormalization over a perfectoid ring. Proposed by Kiran Kedlaya, 27 April 2016.*

**Statement.** Let $A$ be a perfectoid ring, and let $B$ be the seminormalization, in the sense of Swan, of a finite $A$-algebra. Is the completion of $B$, or failing that its uniform completion, perfectoid?

**Known.** The list records no answer. [Ishizuka–Navarro Chafloque][IN] study the closely related perfectoidizations of finite algebras over a perfectoid ring.

**Here.** Yes for the uniform completion over every complete perfectoid Tate ring, and for the $p$-adic completion over integral perfectoid rings. The completion for the module topology can fail when the seminormalization is not finite. [Question 20](Q20/README.md)

### Problem 21

*Perfectoid residue fields. Proposed by Kiran Kedlaya, 28 April 2016.*

**Statement.** Let $(A,A^+)$ be a Huber pair such that every point of $X=\mathrm{Spa}(A,A^+)$ has perfectoid residue field. Under what conditions is $X$ a perfectoid space, or $A$ a perfectoid ring?

**Known.** Some condition is needed: Kedlaya's example for Problem 4 is stably uniform with perfectoid residue fields, but is not perfectoid. Kedlaya singles out completed direct limits of finite étale towers of affinoid algebras over a perfectoid field as an important special case.

**Here.** For every prime there is a finite étale tower in characteristic $p$ whose completed limit is stably uniform and sheafy, with perfectoid residue fields, but is not perfectoid. There is also an exact criterion in characteristic $p$, by simultaneous approximate $p$-th roots. [Question 21](Q21/README.md)

### Problem 22

*Finiteness under tilting. Proposed by Kiran Kedlaya, 28 April 2016.*

**Statement.** Let $f:A\to B$ be a morphism of perfectoid rings corresponding to a morphism $g:R\to S$ of perfect rings. Is $f$ finite if and only if $g$ is finite?

**Known.** The equivalence holds with "finite étale" (almost purity) or "surjective" ([Kedlaya–Liu I][KL1], [II][KL2]) in place of "finite". [Ishiro–Nakazato–Shimomoto][INS], Proposition 3.42, prove a related result for the transition maps of perfectoid towers.

**Here.** Yes for continuous maps of perfectoid Tate rings and for maps of integral perfectoid rings. In the integral case the bounds on the number of generators agree as well. [Question 22](Q22/README.md)

### Problem 23

*Endomorphisms and the tame field. Proposed by Kiran Kedlaya, 28 April 2016.*

**Statement.** Let $K$ be a completed algebraic closure of $\mathbf F_p((t))$, and let $f:K\to K$ be a continuous endomorphism such that $f(t)$ is not integral over the completion of the maximal tamely ramified extension of $\mathbf F_p((t))$ in $K$. Must $f$ fail to be surjective?

**Known.** Nonsurjective continuous endomorphisms exist, by [Matignon–Reversat][MR] (1984), Theorem 2; [Kedlaya–Temkin][KT] gave a simpler proof in this case. The corresponding question for the completed perfect closure has a positive answer ([Kedlaya][KedPerfect]).

**Here.** No: for every prime there is an automorphism with this property. [Question 23](Q23/README.md)

### Problem 24

*Flatness of rational localization. Proposed by Kiran Kedlaya, 16 September 2016.*

**Statement.** Let $(A,A^+)\to(B,B^+)$ be a rational localization of Tate Huber pairs. Is $A\to B$ necessarily flat?

**Known.** Yes if $A$ is strongly noetherian (Huber). If $A$ is sheafy, a weaker property called pseudoflatness holds. The general answer is no: a comment of 2019 by Alex Mathers derives a counterexample from the [Stacks Project, Tag 0AL8](https://stacks.math.columbia.edu/tag/0AL8).

**Here.** A nonflat example with $A$ perfectoid. [Question 24](Q24/README.md)

### Problem 25

*Limits along an endomorphism. Proposed by Kiran Kedlaya, 22 September 2016.*

**Statement.** Let $X$ be a rigid analytic space over a perfectoid field $K$, and let $f:X\to X$ be a finite flat morphism. Under what conditions is the inverse limit along $f$, as a tilde-limit, a perfectoid space?

**Known.** The limit is perfectoid for the $p$-th power map on a toric variety and for multiplication by $p$ on an abelian variety; for the latter see [Blakestad et al.][BGHSSWY]. Kedlaya notes that even the one-dimensional case would be of interest.

**Here.** For strict affinoids, the limit is perfectoid exactly when every element of the canonical reduction becomes a $p$-th power after some iterate of the reduced map, and one explicit iterate decides this. For general spaces there is only a test on the finite stages. [Question 25](Q25/README.md)

### Problem 26

*A cohomological criterion for affinoids. Proposed by Kiran Kedlaya, 2 January 2017.*

**Statement.** By examples of Qing Liu, acyclicity of coherent sheaves does not pick out the affinoid spaces among quasicompact rigid analytic spaces. Is there a similar failure for affinoid perfectoid spaces among perfectoid spaces?

**Known.** Only the rigid analytic case, from [Liu's 1988 note][Liu]. [Maculan–Poineau][MP] relate these examples to notions of Stein space. We found no earlier perfectoid example.

**Here.** Yes, there is such a failure. [Question 26](Q26/README.md)

### Problem 27

*Torsion in integral cohomology. Proposed by Kiran Kedlaya, 11 June 2017.*

**Statement.** Let $(A,A^+)$ be a Huber pair with $A$ Tate. Is $H^1(\mathrm{Spa}(A,A^+),\mathcal O^+)$ always annihilated by some topologically nilpotent unit of $A$?

**Known.** Not without a further condition. Gabber's comment of 2017 notes that the torsion is unbounded for a reduced affinoid algebra that is not seminormal, so seminormality should be assumed. [Hansen–Kedlaya][HK], Proposition 6.7, prove more generally that for sheafy uniform $A$ the property forces $A$ to be seminormal. For reduced affinoid algebras over a mixed-characteristic field it is equivalent to seminormality (Theorem 10.3). Kedlaya expects the general answer to be no; we found no seminormal counterexample.

**Here.** No, even for seminormal $A$. Over every complete nontrivially valued field there is a reduced seminormal stably uniform Tate algebra with unbounded torsion. It is not noetherian. [Question 27](Q27/README.md)

### Problem 28

*Strict multiplication and rational localization. Proposed by Kiran Kedlaya, from a question of Peter Scholze, 11 October 2017.*

**Statement.** Are there a Huber pair $(A,A^+)$, with $A$ Tate or even perfectoid, and an element $f\in A$ such that $f$ is not a zero-divisor and $fA$ is closed, but $f$ restricts to zero on some rational subspace of $\mathrm{Spa}(A,A^+)$?

**Known.** Scholze constructed a perfectoid ring $A$ and an element $f$ for which multiplication by $f$ is a strict inclusion on $A$ but not on every rational localization. [Kedlaya–Liu II][KL2], Example 2.4.2, say that an example where $f$ becomes a zero-divisor would be of great interest.

**Here.** Yes, with $A$ perfectoid, in every prime characteristic and over every $\mathbf C_p$. The example of Birkbeck–Torzewski for Problem 7 also answers the Tate case. [Question 28](Q28/README.md)

### Problem 29

*Flatness of Tate algebras. Proposed by Bogdan Zavyalov, 6 June 2019.*

**Statement.** Let $A\to B$ be a flat continuous morphism of complete, strongly noetherian Tate Huber rings. Is $A\langle T\rangle\to B\langle T\rangle$ flat?

**Known.** Yes for algebras topologically of finite type over a complete rank-one valuation field. No in general, even with noetherian rings of definition: Gabber's comment of March 2021 gives an explicit counterexample.

**Here.** Not formalized.

### Problem 30

*Noetherian stalks. Proposed by Bogdan Zavyalov, 6 June 2019.*

**Statement.** Let $X=\mathrm{Spa}(A,A^+)$ for a complete, strongly noetherian Tate Huber pair. Is the stalk $\mathcal O_{X,x}$ noetherian for every $x\in X$?

**Known.** Yes for pairs topologically of finite type over a complete rank-one valuation field, by an argument of Temkin. Gabber's comment of March 2021 extends this, using Fujiwara–Kato, Theorem II.8.3.6, to $A$ with a ring of definition that is noetherian, or topologically of finite type over a microbial complete valuation ring.

**Here.** No. In every prime characteristic a one-dimensional strongly noetherian Tate domain has a nonnoetherian stalk at a rank-one point. It is not uniform. A uniform domain of dimension two in characteristic two also has such a stalk, but the argument in the [notes](../../notes/Problem30Uniform.md) that it is strongly noetherian is not in Lean and is under review. [Question 30](Q30/README.md)

### Problem 31

*Strongly noetherian outside the ideal of definition. Proposed by Kiran Kedlaya, via David Hansen, 29 November 2019.*

**Statement.** Let $A$ be an adic ring with finitely generated ideal of definition $I$. Suppose that for all $n\geq0$ the complement of the zero locus of $I$ in $\mathrm{Spec}\,A\langle T_1,\ldots,T_n\rangle$ is noetherian. Is $A$ sheafy?

**Known.** Yes, by [Zavyalov][Zavyalov]. Zavyalov's comment on the list gives a corrected form of the statement: a Huber ring is sheafy if it has a ring of definition satisfying this condition.

**Here.** Not formalized.

### Problem 32

*Tensor products with affinoid algebras. Proposed by Kiran Kedlaya, 7 July 2020.*

**Statement.** Let $A$ be a perfectoid ring over a perfectoid field $K$, and let $B$ be an affinoid algebra over $K$. Is $A\widehat\otimes_KB$ sheafy?

**Known.** Yes if $B$ is seminormal, because $B$ is then weakly sousperfectoid in the sense of [Hansen–Kedlaya][HK] and this passes to the completed tensor product. In general, completed tensor products of sheafy rings are not known to be sheafy ([Kedlaya's 2017 lecture notes][KedAWS], Section 2.4).

**Here.** Yes for every affinoid algebra $B$, at arbitrary positive polyradii. [Question 32](Q32/README.md)

### Problem 33

*Sheafiness of Witt vectors. Proposed by Kiran Kedlaya, 7 July 2020.*

**Statement.** Let $(R,R^+)$ be a perfectoid Huber pair of characteristic $p$. Give $W(R^+)$ the $(p,[x])$-adic topology for a topologically nilpotent unit $x$ of $R$. Is $W(R^+)$ sheafy as a Huber ring?

**Known.** Yes, by [Z. Liu][LiuAinf] (2024), Theorem 1.1, who also proves that the structure sheaf is acyclic. Kedlaya had noted that the statement holds away from the zero locus of $(p,[x])$.

**Here.** A separate, formalized proof of sheafiness, for every perfect ring of characteristic $p$ complete and separated for $(x)$. [Question 33](Q33/README.md)

### Problem 34

*Perfectoid fibres. Proposed by Kiran Kedlaya, 10 September 2020.*

**Statement.** Let $Y\to X$ be a morphism of adic spaces such that $X$ is perfectoid, $Y$ is uniform, and the fibre over each point of $X$ is perfectoid. Is $Y$ perfectoid?

**Known.** Kedlaya's comment says yes if $X$ is affinoid perfectoid, $Y$ is affinoid and uniform, and each fibre is affinoid perfectoid. The list gives no proof or reference. We found no other work on the question.

**Here.** No, for every odd prime, with fibres taken over completed residue pairs. Under that convention the example also contradicts the comment above. [Question 34](Q34/README.md)

### Problem 35

*Stably uniform replacement. Proposed by Kiran Kedlaya, 29 October 2020.*

**Statement.** Let $(A,A^+)$ be a Tate Huber pair. Is there always a map to a stably uniform Huber pair $(B,B^+)$ inducing a homeomorphism of adic spectra and isomorphisms of completed residue fields?

**Known.** Kedlaya notes that one can construct a specific pair from $(A,A^+)$ which must be $(B,B^+)$ if the latter exists, and suggests using it to look for a counterexample. We found no earlier answer.

**Here.** No. [Question 35](Q35/README.md)

### Problem 36

*When is an endomorphism an automorphism? Proposed by Kiran Kedlaya, 5 February 2021.*

**Statement.** Let $K$ be a completed algebraic closure of $\mathbf F_p((t))$, and let $f:K\to K$ be an endomorphism. Under what conditions is $f$ an isomorphism? In particular, is it necessary or sufficient that $f(t)$ is algebraic over the completion of the maximal tame extension of $\mathbf F_p((t))$?

**Known.** Nonsurjective examples exist ([Matignon–Reversat][MR], [Kedlaya–Temkin][KT]). For the completed perfect closure, the automorphisms are exactly the composites of a power of Frobenius with an automorphism of $\mathbf F_p((t))$ ([Kedlaya][KedPerfect]). [Temkin][Temkin] showed that the analytic algebraically closed subfields of $K$ are totally ordered by inclusion, which constrains the image of $f$. We found no earlier result on the tame condition.

**Here.** For continuous $f$ the condition is sufficient but not necessary. Without continuity it is not sufficient. There are exact criteria in both cases. [Question 36](Q36/README.md)

### Problem 37

*Excellence of Tate algebras. Proposed by Kiran Kedlaya, 24 February 2021.*

**Statement.** Let $A$ be a complete, strongly noetherian Tate Huber ring. If $A$ is excellent as a ring, is $A\langle T\rangle$ excellent?

**Known.** Kedlaya guessed no, and Gabber suggested that this may happen even when $A$ has a noetherian ring of definition. The answer is yes if $A$ has an *excellent* noetherian ring of definition; this follows from Gabber's theorem that ideal-adic completion preserves excellence, proved in [Kurano–Shimomoto][KS].

**Here.** No. The topology in the example is not uniform, and the ring does not come with a noetherian ring of definition, so Gabber's stronger suggestion is not settled. Finiteness of Frobenius does pass to Tate algebras in any number of variables. [Question 37](Q37/README.md)

### Problem 38

*Subfields of a tilt. Proposed by Ehsan Shahoseini, 24 February 2021.*

**Statement.** Let $K$ be a perfectoid field of characteristic $0$, and let $E$ be a perfectoid subfield of its tilt $K^\flat$. Is $E$ necessarily the tilt of a perfectoid subfield of $K$?

**Known.** No. Gabber's comment of March 2021 gives examples with $[K^\flat:E]$ finite, where $K$ is the completion of $\mathbf Q_p(\mu_{p^\infty})$. Kedlaya and Shahoseini (April 2021) give others with $K=\mathbf C_p$, using the nonsurjective endomorphisms of Problem 36.

**Here.** Not formalized.

### Problem 39

*Torsion cohomology and ring theory. Proposed by Kiran Kedlaya, 15 March 2021.*

**Statement.** Let $A$ be an affinoid algebra over a nonarchimedean field, and let $j$ be a positive integer. Suppose that for $i=1,\ldots,j$ the group $H^i(\mathrm{Spa}(A,A^+),\mathcal O^+)$ is killed by some topologically nilpotent unit of $A$. Can this condition be described ring-theoretically in terms of $A$? (The list introduces the integer as $n$ but then uses $j$.)

**Known.** For $j=1$ the condition is equivalent to $A$ being seminormal (Kedlaya's comment); [Hansen–Kedlaya][HK], Theorem 10.3, prove this for reduced $A$ in mixed characteristic. In characteristic zero, [Torti][Torti], Theorem 1.2, shows that normal affinoids satisfy the condition for every $j$, extending Bartenwerfer's result for smooth ones.

**Here.** Partial. The condition is equivalent to explicit equations in a subring determined by the abstract ring. These equations express Čech cohomology, and we have no structural condition like seminormality. [Question 39](Q39/README.md)

### Problem 40

*Fibrewise perfectoid limits. Proposed by Kiran Kedlaya, 26 April 2022.*

**Statement.** Let $(X_n\to S)$ be an inverse system of morphisms to an affinoid perfectoid space $S$. Suppose that for each $s\in S$ the system of fibres $X_n\times_Ss$ has a perfectoid tilde-limit. Does the original system have a perfectoid tilde-limit?

**Known.** The motivating case is the universal family of abelian varieties over part of a perfectoid Siegel modular variety, with multiplication by $p$. The condition on fibres holds there by [Blakestad et al.][BGHSSWY], who raise the case of families in Remark 2.12. We found no earlier answer.

**Here.** No in general, for every odd prime, by a constant tower. There are sufficient conditions for smooth and nodal towers, and a tower with perfectoid limit is constructed from any split node. The [notes](../../notes/Problem40GoodReduction.md) treat multiplication by $p$ on elliptic schemes; the geometric steps are not in Lean and are under review. Higher-dimensional families of abelian varieties are not settled. [Question 40](Q40/README.md)

## Verification

From the repository root:

```bash
python3 scripts/check_layout.py --check-relocation
bash prepare.sh
bash verify.sh
```

The first command is a static import, independence and source-preservation check. The latter commands install the pinned dependencies, build every main-project solution, audit all project-origin declarations and run the [non-vacuity checks](../../NonVacuity.lean). [Question 7](Q07/README.md) has a separate build and certificate procedure. Historical logs predate the layout change; current CI results determine whether the reorganized tree has compiled.

[list]: https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book
[BGHSSWY]: https://arxiv.org/abs/1804.04455
[BT]: https://cbirkbeck.github.io/uniform-sheafy-tate-domains/
[BV]: https://arxiv.org/abs/1404.7020
[Conrad]: https://math.stanford.edu/~conrad/papers/irredpaper.pdf
[HeSen]: https://arxiv.org/abs/2407.14488
[HK]: https://kskedlaya.org/papers/criteria.pdf
[IN]: https://arxiv.org/abs/2606.12229
[INS]: https://arxiv.org/abs/2203.16400
[Jiang]: https://escholarship.org/uc/item/0fq2m1vk
[KedAinf]: https://arxiv.org/abs/1602.09016
[KedAWS]: https://swc-math.github.io/aws/2017/2017KedlayaNotes.pdf
[KedBanach]: https://arxiv.org/abs/1602.09004
[KedPerfect]: https://arxiv.org/abs/1602.09051
[KL1]: https://arxiv.org/abs/1301.0792
[KL2]: https://arxiv.org/abs/1602.06899
[KS]: https://arxiv.org/abs/1609.09246
[KT]: https://arxiv.org/abs/1506.00742
[Liu]: https://www.math.u-bordeaux.fr/~qliu/articles/cras.pdf
[LiuAinf]: https://arxiv.org/abs/2411.03573
[Mihara]: https://arxiv.org/abs/1403.7856
[MP]: https://arxiv.org/abs/1711.04008
[MR]: https://www.math.u-bordeaux.fr/~mmatigno/MR-JAl.pdf
[QiuYu]: https://arxiv.org/abs/2609.08287
[Temkin]: https://arxiv.org/abs/1610.09162
[Torti]: https://arxiv.org/abs/2504.12468
[Wang]: https://arxiv.org/abs/2608.04897
[Zavyalov]: https://arxiv.org/abs/2102.02776
