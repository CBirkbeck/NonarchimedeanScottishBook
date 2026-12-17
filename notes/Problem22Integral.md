# Problem 22. Integral perfectoid rings

Let $p$ be prime and $f\colon A\to B$ a unital homomorphism of integral
perfectoid rings at $p$, in the sense of
`TauCeti.Perfectoid.IsIntegralPerfectoid`. Write
$A^\flat=\varprojlim_{z\mapsto z^p} A/pA$ and
$A_{\mathrm{inf}}(A)=W(A^\flat)$, with the same conventions for $B$.

**Theorem.** The following ring homomorphisms are finite simultaneously.

$$
 f,\qquad A/pA\longrightarrow B/pB,\qquad
 f^\flat\colon A^\flat\longrightarrow B^\flat,\qquad
 W(f^\flat)\colon A_{\mathrm{inf}}(A)\longrightarrow A_{\mathrm{inf}}(B).
$$

Here finite means that the target is a finitely generated module over
the source. In fact the possible finite lengths of generating lists
are the same for all four maps. More precisely, for a finite index set
$I$ let $v_i\in B$ and $w_i\in B^\flat$ satisfy
$v_i\bmod p=(w_i)_0$ for every $i\in I$. Then $v$ generates over $A$
if and only if $w$ generates over $A^\flat$. One can take $v_i=w_i^\sharp$.
For $u_i\in A_{\mathrm{inf}}(B)$ the analogous test uses $v_i=\theta_B(u_i)$.

No flatness, $p$-torsion-freeness or advance finiteness assumption is needed.
The proof works directly with rings and adic completeness. The separate
[Tate theorem](../LocalPerfectoid/Questions/Q22/FinitePreservation.lean)
treats continuous maps after passing to Tate rings.

## Lifting a specified family

Consider a commutative square from $f\colon A\to B$ to $g\colon R\to S$
whose vertical maps $\alpha\colon A\to R$ and $\beta\colon B\to S$ are
surjective. Suppose $A$ is $J$-adically complete, $B$ is $JB$-adically
separated, and $\ker\beta=JB$. For a finite family $v$ in $B$, the map
$$
 A^I\longrightarrow B,\qquad
 (a_i)\longmapsto\sum_{i\in I} f(a_i)v_i
$$
is surjective if and only if $(\beta(v_i))$ generates $S$ over $R$.
Indeed, a representation in $S$ lifts coefficient by coefficient along
$\alpha$ to a representation modulo $JB$. The source $A^I$ is
$J$-adically precomplete since $I$ is finite. The complete Nakayama lemma
`surjective_of_mkQ_comp_surjective` now gives surjectivity onto $B$.
Conversely one reduces each representation along $\beta$.

For $J=(p)$ this tests any specified family in $B$ on its reduction in $B/pB$.
Both rings are $p$-adically complete and separated by integral perfectoidness.

## The same reduction on the tilt

Suppose $B$ is nonzero, so $A$ is nonzero as well. Choose a generator
$\xi$ of the kernel of Fontaine's map $\theta_A$ and let $t=\xi_0\in A^\flat$
be its zeroth Witt component. Tau Ceti proves that $\eta=W(f^\flat)(\xi)$
generates $\ker\theta_B$ in `WittVector.ker_fontaineTheta_eq_span_map`.
In particular $\eta_0=f^\flat(t)$. Both $A^\flat$ and $B^\flat$ are
complete and separated for $(t)$ and $(f^\flat(t))$ respectively by
`IsIntegralPerfectoid.isAdicComplete_span_coeff_zero`.

For either ring the projection of the tilt to its zeroth coordinate
is onto by surjectivity of Frobenius modulo $p$. Its kernel on $A^\flat$
is $(t)$. Indeed $t^\sharp$ is associated to $p$, and
`IsIntegralPerfectoid.dvd_iff_untilt_dvd` gives
$$
  x_0=0\iff p\mid x^\sharp
     \iff t^\sharp\mid x^\sharp\iff t\mid x.
$$
The argument with $\eta$ gives precisely $(f^\flat(t))$ on $B^\flat$.
The projections commute with $f^\flat$ and the reduction of $f$. Apply
the lifting argument with $J=(t)$ to obtain the same generating test in
$B/pB$. This uses the additive projection to $B/pB$ throughout. The sharp
map is used only to choose representatives and check divisibility.

Finally the Witt rings of the tilts are $p$-adically complete, and their
constant coefficient maps are surjective with kernels $(p)$ since the
tilts are perfect. A third application gives the comparison for Witt vectors.
The formula $\theta_B(u)\bmod p=(u_0)_0$, taking the Witt component first,
identifies this test with the test on the Fontaine images.

## Lean declarations and the zero ring

[Integral.lean](../LocalPerfectoid/Questions/Q22/Integral.lean) proves
`LocalPerfectoid.ScottishBook.problem22_integral` using `PreTilt.map`.
Mathlib's ring instance on `PreTilt` requires $p$ to be a nonunit.
`problem22_integral_of_nontrivial` supplies the two required instances
from integral perfectoidness and $B\ne 0$. When $B=0$ the target and its
tilt are both zero, and the maps onto them are surjective.
`problem22_integral_zero` checks finiteness of $f$, uniqueness of the
compatible sequences in the target and surjectivity on these sequences,
without a ring instance on that tilt.

Within `LocalPerfectoid.ScottishBook.Integral`, the family comparisons are
`generates_iff_modP`, `generates_iff_preTilt`, `generates_sharp_iff`,
`exists_generates_iff_preTilt` and `generates_fontaineTheta_iff`.
The remaining finiteness comparisons are `finite_iff_modP`,
`finite_witt_iff` and `finite_iff_ainf`.
