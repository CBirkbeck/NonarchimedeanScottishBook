# Question 2 — cases, descent and the counterexample

14 December 2026. [Lean proves the negative answer](PerfectoidSpace.lean) for complete sheafy stably uniform Tate domains in mixed characteristic at all primes, using [two successive roots](../../../notes/Problem2Lean.md). The separate [proof for review](../../../notes/Problem2Sheafy.md) constructs a mixed-characteristic stably uniform counterexample. Sections 3 and 4 of that proof explain how the [binomial identities](BinomialCarry.lean) change the image of a difference map under tilting. The quantitative Lean results reviewed below remain sufficient conditions for descent.

## The question and all cases mentioned in the book

Let `(A,A⁺)` be a complete Tate Huber pair. If its associated space is perfectoid at a prime `p`, must `A` be perfectoid? Completeness is part of the convention: an incomplete ring cannot in general be recovered from the global sections of its completed spectrum.

The original rational presheaf must be distinguished from the associated space in the functorial convention. The earlier eight-chart counterexamples have genuine perfectoid completed rational localisations covering the spectrum, but their original presheaves fail the sheaf condition. They do not answer the case with sheafiness imposed. See [SCOPE.md](../../../SCOPE.md) for the formal geometric endpoint and its interpretation.

| Additional hypothesis | Conclusion and provenance |
| --- | --- |
| None | Negative already in Buzzard–Verberkmoes, Proposition 13. |
| Uniform, characteristic `p` | Negative for every prime, by this repository's complete uniform domain with a perfectoid rational cover. |
| Uniform, mixed characteristic | Negative over every `ℂ_p`, by the mixed construction here. |
| Sheafy, characteristic `p` | Positive; the known descent proof is formalized in `Shared/StableDescent.lean`. |
| Stably uniform, characteristic `p` | Positive, because stable uniformity implies sheafiness. |
| Sheafy or stably uniform, mixed characteristic | Negative over every `ℂ_p`, proved in [PerfectoidSpace.lean](PerfectoidSpace.lean). |
| Sheafy, with affinoid perfectoid tilt | Positive by the affinoid-untilt theorem. |
| An affinoid subdomain of one affinoid perfectoid space | Positive by Kedlaya's 10 September 2020 observation, for the actual affinoid presentation and its global sections. |

The last condition requires one ambient affinoid perfectoid space; it is stronger than having separate perfectoid members of an atlas. The affine-tilt and subdomain statements are results from the literature, not new formalizations here. They cannot be applied to the nonsheafy presentation merely because its associated space has a perfectoid model.

## The exact reduction between the remaining hypotheses

Under a finite perfectoid rational cover of a complete Hausdorff Tate presentation, its original structure presheaf is a sheaf if and only if the original ring is stably uniform. This holds without any characteristic or initial uniformity assumption.

To prove the forward direction, intersect an arbitrary rational open `V` with the cover. Each intersection has a uniform section ring, because perfectoid rings are stably uniform. The topological sheaf condition gives the induced topology from the product of these section rings. Boundedness of power-bounded elements descends to the section ring on `V`. Thus every rational section ring is uniform. The reverse implication is the standard stable-uniformity theorem for sheafiness.

This is Kedlaya–Liu, Foundations, Remark 2.8.11, now checked in [LocalUniformity.lean](LocalUniformity.lean). Its intermediate theorem treats arbitrary rational covers by stably uniform rings. It does not prove perfectoidness in mixed characteristic.

In characteristic `p`, the stronger descent argument works because the local roots are unique. They agree on overlaps and therefore glue by sheafiness. Reducedness also descends, giving injectivity of Frobenius as well as surjectivity. The corresponding proof is in [StableDescent.lean](../../Shared/StableDescent.lean).

## Earlier sufficient conditions for positive descent

There is a rigorous quantitative sufficient condition. Its new formalization is
`LocalPerfectoid/Questions/Q02/CechCriterion.lean`. The two public theorems are
`ScottishBook.Question02.CechCriterion.exists_approximate_root_of_cech_bound` and
`ScottishBook.Question02.CechCriterion.perfectoid_of_small_cech_lifting`.

The criterion explains exactly what a bounded Čech argument proves. It does not
derive the needed small bound from sheafiness or stable uniformity, and it does
not establish a new general answer to Question 2. No mathematical novelty over
the literature's quantitative gluing discussion is asserted.

## Geometric interpretation of every hypothesis

Let K be a mixed-characteristic perfectoid field, and let A be a complete uniform
Banach K-algebra, with its spectral norm. Suppose a finite rational cover has
perfectoid rings A_i and perfectoid pairwise overlap rings A_ij. Set

    B = product_i A_i,     C = product_(i,j) A_ij,
    i : A -> B,           delta = d0 - d1 : B -> C.

Products have supremum spectral norms. For an actual sheafy rational cover,
`i(A) = ker(delta)`. The covering of the spectrum gives the isometry
`|i(a)| = |a|`, and the overlap restrictions are contractive. These norm and
equalizer properties are explicit hypotheses in the abstract Lean theorem.

Choose one compatible system of roots of a scalar pseudouniformiser from K,
whose pth power divides p in K°. Its images give the systems used in A, B and C.
The formal theorem uses their spectral gauges: the power-multiplicative norms
normalized to give the chosen scalar value 1/2. This is not an additional
assumption of perfectoidness of A. Uniformity, completeness and the existence of
scalar compatible roots are available for uniform Banach algebras over K.

Assume explicitly that some real c >= 1 has the following lifting property:

    for every b in B there is e in B with
    delta(e) = delta(b),   |e| <= c |delta(b)|.

This is a bound for lifting elements of the image of delta, not a claim that
delta is onto all of C. Require the quantitative inequality

    c^p |p|_B < 1.

Then A is perfectoid. The abstract theorem does not need C itself to be
perfectoid, although rational overlaps are perfectoid in the intended setting.
It needs the displayed power-multiplicative spectral gauge on C and the two
contractive restriction maps. Neither exact roots of arbitrary elements nor
integral Čech exactness is assumed.

## Complete proof of the criterion

1. Let a be in A°. Since B is perfectoid, choose b in B° such that
   `|i(a) - b^p| <= |p|_B`.

2. Put u = d0(b) and v = d1(b). Both have norm at most one. Compatibility of
   i(a) on the overlap and contractivity give
   `|u^p - v^p| <= |p|_B`.
   The polynomial `(u-v)^p - (u^p-v^p)` is p times an integral polynomial in
   u and v, so its norm is at most `|p|_C <= |p|_B`. Power multiplicativity
   therefore gives `|delta(b)|^p <= |p|_B`.

3. Apply the lifting bound to get e with the same discrepancy. Then
   `|e|^p <= c^p |p|_B = rho < 1`. Thus e is integral, and b-e is compatible.
   The equalizer hypothesis gives y in A with i(y)=b-e.

4. The same integral binomial estimate gives
   `|i(a) - (b-e)^p| <= max(|p|_B, |e|^p) <= rho`.
   The isometry of i yields `|a-y^p| <= rho < 1`.

5. Apply the compatible-root metric criterion already proved in
   `TauCeti/RingTheory/Perfectoid/PseudoUniformizerRoots/MetricCriterion.lean`:
   `isPerfectoidTateRing_of_exists_gauge_sub_pow_le`.
   Explicitly, choose a sufficiently deep scalar root varpi_n so that
   `rho < |varpi_n|^p < 1`. The closed-ball/divisibility description of the
   spectral gauge makes each approximation error divisible by varpi_n^p in A°.
   The approximate root y is power bounded, because both a and a-y^p are.
   The scalar varpi_n is a pseudouniformiser with varpi_n^p dividing p in A°.
   Surjectivity of the required Frobenius quotient is now exactly the
   definition-level perfectoid criterion. It implies surjectivity modulo p
   by the existing complete-ring equivalence.

Only scalar roots are used in step 5. There is no assertion that arbitrary
elements of a mixed-characteristic perfectoid ring have exact pth roots.

## What strictness does and does not give

A topological sheaf equalizer identifies A with a closed complete kernel in B.
By itself it does not say that im(delta) is closed. The open mapping theorem
cannot be applied to the image as a Banach space unless that is established.
For comparison, over any nonarchimedean field with a small nonzero pi, the map
`c0(K) -> c0(K)`, `(x_n) |-> (pi^n x_n)`, has closed zero kernel but nonclosed
image. This is a functional-analysis warning, not a geometric counterexample.

In the actual setting of Question 2, KL1 Remark 2.8.11 supplies more: a sheafy
adic Banach ring with a rational cover by stably uniform rings is itself stably
uniform. Perfectoid charts are stably uniform. Thus the sheafy and stably
uniform residual cases coincide in this rational-cover setting. Alternatively,
KL1 Theorem 2.7.7 gives the Tate sheaf property directly from sheafiness.
Tate acyclicity identifies the image of the Čech differential with the closed next
cycle space and supplies a finite lifting bound. For a standard Laurent
two-chart cover the exact sequence is already in KL1 Corollary 2.8.9.

This reasoning gives some finite c, not the inequality c^p|p|<1. Almost optimal
lifting (constants arbitrarily close to one) would suffice, but that is a
stronger assertion about integral Čech cohomology.

## Why two tempting improvements fail

### Iterated roots do not dilute the loss

Local p^n-th roots modulo p have overlap discrepancy bounded by
`|p|^(1/p^n)`, which tends to one. Correcting with a fixed lifting factor c
and then raising back produces a possible error `c^(p^n)|p|`. It grows with n
when c>1. This cannot justify replacing c by c^(1/p^n).

For strict homomorphisms of perfectoid rings, KL1 Proposition 3.6.9(c) and KL2
Lemma 3.3.23 do improve a lift constant by pth roots. That proof lifts the pth
power of an element of the image, using the fact that the image is a ring.
The Čech differential is a difference of ring maps; its additive image need
not be closed under pth powers. KL1 Remark 3.6.12 identifies exactly this
obstruction. Applying the ring-homomorphism result to delta would be invalid.

### Changing norm normalization does not dilute the loss

Replacing all spectral norms by their s-th powers replaces c by c^s and |p|
by |p|^s. The quantity in the criterion becomes `(c^p|p|)^s`; whether it is
less than one is unchanged. Taking a deeper scalar pseudouniformiser while
retaining the old numerical lifting constant is not a legitimate shortcut.

## A concrete obstruction to abstract strict-equalizer descent

The need to use the geometry of a rational cover can be seen in a simple test case, using the standard Kummer coefficient calculation in Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Lemma 5.5. Set

\[
K=\mathbf C_p,\qquad B=K\langle T^{\pm1/p^\infty}\rangle,
\]

and choose compatible primitive roots of unity `ζ_{pⁿ}`. The isometric automorphism

\[
\sigma(T^{1/p^n})=\zeta_{p^n}T^{1/p^n}
\]

has fixed ring `A=K⟨T^{±1}⟩`. Indeed, the Gauss expansions in `B` have exponents in `ℤ[1/p]`, and the character multiplying a monomial is trivial exactly at the integer exponents. The ring `A` is complete and stably uniform, but is not perfectoid: modulo `p`, a `p`-th power has Laurent exponents divisible by `p`, so `T` has no Frobenius preimage in `A°/p`.

Nevertheless, `δ=id−σ` has closed image and a finite, optimal lifting constant. Its image is the closed subspace spanned by noninteger exponents. For an exponent of reduced denominator `pⁿ`, the corresponding nonzero diagonal coefficient has norm

\[
|1-\zeta_{p^n}^a|
=|p|^{1/(p^{n-1}(p-1))}\ge |\zeta_p-1|.
\]

Division by these coefficients preserves the convergent Gauss expansions. The inverse on the noninteger-exponent subspace therefore has norm

\[
c=|\zeta_p-1|^{-1}=|p|^{-1/(p-1)}.
\]

This is optimal, as the monomial `T^{1/p}` shows; adding an invariant to a lift cannot change its fractional coefficient. Consequently `cᵖ|p|=|p|^{-1/(p-1)}>1`, so the verified criterion does not apply. The image is visibly not closed under powers: it contains `T^{1/p}` and not its `p`-th power `T`.

This is **not a counterexample to Question 2**. The torus tower is a pro-étale Kummer cover, not a rational cover. The equalizer diagram also does not have the full rational Čech acyclicity: the one-generator difference map has nonzero cokernel. The calculation proves only that a perfectoid source, a stably uniform equalizer, and finite strictness by themselves do not imply perfectoidness. Any full solution must use additional rational-cover geometry or integral cohomology.

With the definitions in KL1, Definition 2.1.2, this also shows that the expectation as stated in Remark 3.6.12 fails: the difference of these two perfectoid ring automorphisms is strict but is not almost optimal. No novelty or priority claim is made. This does not contradict the proved results about single ring homomorphisms or about untilting a difference already strict in characteristic `p`. In fact, if `ε=(1,ζ_p,ζ_{p²},…)∈K♭`, the tilted automorphism sends `T♭` to `εT♭`. Its difference on `(T♭)^{p^m}` has norm `|1−ε|^{p^m}→0` while the quotient source norm is one, so the tilted difference is not strict. This Kummer calculation is a written mathematical proof; it has not been added as a Lean endpoint.

## Integral acyclicity and later positive results

Mihara's Theorem 4.11 gives an exact formulation over a perfectoid field: a sheafy affinoid ring is perfectoid if and only if it has a perfectoid rational cover whose augmented integral Čech complex is almost exact through the overlap term. This is his “almost 2-acyclic” condition; the indexing places the global ring in degree zero, so this is not merely an assertion about the usual second sheaf cohomology. Ordinary Tate acyclicity does not supply this integral condition. A refinement by perfectoid rational charts does not automatically remove the intrinsic almost cohomological obstruction.

Tongmu He's *Purity for Perfectoidness* (2024) supplies a substantial further positive case. Theorem 1.15 proves locality for filtered colimits of semistable affine integral models over the algebraic closure of a complete discretely valued coefficient field. The more general Theorem 10.22 uses integral closedness and Riemann–Zariski faithfulness of Faltings cohomology; Example 10.24 verifies that hypothesis for specified towers. These integral hypotheses do not follow from ordinary sheafiness or analytic acyclicity. Semistable alterations supply a covering algebra, not the same original affine algebra. The paper's later curve results concern completed étale cohomology and are not an unrestricted perfectoidness theorem for global rings.

The affinoid-tilt theorem and Kedlaya's 2020 affinoid-subdomain argument also remain positive cases. A general atlas does not yet put us in either one. A product of chart rings gives a perfectoid cover mapping to the original space; an ambient embedding would need maps in the opposite direction and enough global functions. Constructing those functions is part of the missing argument.

## Literature and source locations

All sources here are primary. The live wiki includes a positive subdomain
case added in September 2020, beyond the earlier paper formulations.

* Original Question 2, and the 2020 affinoid-subdomain observation:
  https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book
* Kedlaya–Liu, *Relative p-adic Hodge theory: foundations*,
  https://arxiv.org/pdf/1301.0792
  Corollary 2.8.9 (Laurent-cover exactness), Remark 2.8.11 (local stable
  uniformity plus sheafiness), Proposition 3.1.16 (characteristic-p descent),
  Remark 3.6.12 (difference-map obstruction), Remark 3.6.27 (norm control in
  the mixed-characteristic problem).
* Kedlaya–Liu, *Relative p-adic Hodge theory II: imperfect period rings*,
  https://arxiv.org/pdf/1602.06899
  Lemma 3.3.23 (strict ring homomorphisms are almost optimal),
  Proposition 3.4.12 (affinoid tilt implies affinoid untilt),
  Remark 3.4.13 (scope). The wiki's old proposition number 3.4.10 is outdated
  for the current arXiv version.
* Buzzard–Verberkmoes, *Stably uniform affinoids are sheafy*,
  https://arxiv.org/pdf/1404.7020
  Corollary 10 (characteristic-p positive case), Proposition 13 (original
  counterexample without a sheaf hypothesis).
* Scholze, *Perfectoid spaces*,
  https://www.math.uni-bonn.de/people/scholze/PerfectoidSpaces.pdf
  Proposition 6.17 (the affinoid-tilt positive case over a perfectoid field).
* Mihara, *On Tate's acyclicity and uniformity of Berkovich spectra and adic spectra*,
  https://arxiv.org/abs/1403.7856
  Definition 4.10 and Theorem 4.11 (the integral almost-acyclicity criterion).
* He, *Purity for Perfectoidness*,
  https://arxiv.org/abs/2405.03886
  Theorems 1.15 and 10.22, Definition 10.6, and Example 10.24.
* Scholze, *p-adic Hodge theory for rigid-analytic varieties*,
  https://www.math.uni-bonn.de/people/scholze/pAdicHodgeTheory.pdf
  Lemma 5.5 (the standard Kummer tower and its coefficientwise cohomology calculation).

The preceding literature discussion concerns the earlier search. The new
two-chart argument is separate, and no priority claim is intended.

## Verification at the original descent commit 97174b2

The integrated main project built successfully with the pinned Lean 4.37.0-rc2 toolchain. The module-origin audit checked 5,781 declarations, including 4,331 theorem declarations, across 425 project modules; every transitive axiom was one of `propext`, `Classical.choice`, and `Quot.sound`. The layout check confirmed that the 353 original modules retain their non-import source, accounting for the 26 previously recorded literal definition moves. Historical verification logs were not changed.

Commands run from the repository root:

```bash
lake build LocalPerfectoid:elabArts
lake env lean Audit.lean
python3 scripts/check_layout.py --check-relocation
```
