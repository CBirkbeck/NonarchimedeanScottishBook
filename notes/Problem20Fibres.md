# The ordinary completion of a finite Swan algebra

Let A be a complete Hausdorff perfectoid Tate ring at p. The results
below hold in mixed and positive characteristic, including p=2 and
arbitrary p-torsion. No injectivity of the structure homomorphism is
required. The main declarations are in
[SwanFibers](../LocalPerfectoid/Questions/Q20/SwanFibers.lean) in
the namespace ScottishTwenty.Ordinary.

* For **any integral** Swan-seminormal A-algebra B, every geometric
  fibre is reduced. In fact K ⊗_A B is reduced for every A-field K.
* For a **finite** A-algebra B, Swan seminormality is equivalent to
  reducedness and formal unramifiedness. Equivalently, B is reduced
  and every algebraic fibre is reduced.
* In particular the ordinary separated completion of every finite
  Swan algebra in the module topology is perfectoid. For reduced finite
  algebras this is an equivalence. There is no separation or finite
  presentation hypothesis. A finite algebra of finite presentation is
  Swan-seminormal exactly when it is étale by the
  [projectivity theorem](Problem20FinitePresentation.md).

Here finite means module-finite. The first statement has no topology
on B. For a Swan seminormalization which is only known to be integral,
the general [uniform completion theorem](review/Problem20.md#43-the-unconditional-lean-theorem)
still applies. They can differ even when the input before seminormalization is [finite free of rank two](Problem20Double.md).

## The splitting construction

Take a monic polynomial F of positive degree over A. By
[PerfectoidRoots](../LocalPerfectoid/Questions/Q20/PerfectoidRoots.lean)
there exists a complete Hausdorff perfectoid Tate ring P with a finite
group G acting over A, A embedded as the fixed ring, and a splitting
of F over P. This uses the already verified uniform completion and
invariants theorems for the ordered roots. Only one polynomial needs
to split at a time. Replace the list of roots by all its translates.
This gives a finite equivariant family indexed by a G-set Λ, still
containing an entire factorization. No flatness of P over A is used.

## Algebraic descent from the splitting algebra

Let \(A\) be a ring whose residue fields at all primes are perfect.
Let \(A\to P\) be injective with image \(P^G\) for a finite group
\(G\) of \(A\)-algebra automorphisms. Fix a polynomial \(F\in A[X]\)
and a finite \(G\)-set \(\Lambda\) with an equivariant family of roots
\(t_i\in P\). Assume the family includes a list giving a factorization
of \(F\) into monic linear factors. Define
\[
 E=\{z\in P^\Lambda:\quad z_i-z_j\in\sqrt{(t_i-t_j)},\quad
                    z_{g i}=g z_i\}.
\]
The map \(A[X]/(F)\to E\) sending the root to \((t_i)_i\) is subintegral.
Consequently every root \(b\) of \(F\) in a Swan-seminormal \(A\)-algebra
\(B\) gives a map \(E\to B\) sending the root tuple to \(b\). No topology
on \(B\), integrality of \(B\), or flatness of \(P\) is needed.

Indeed \(P\) is integral over \(A\) by orbit polynomials. Hence so is
\(P^\Lambda\), and therefore both \(E\) and the image of \(A[X]/(F)\)
in \(E\) are integral over \(A\). The map from \(A[X]/(F)\) can have
a nonzero nil kernel.
Every map from the one-root algebra into an algebraically closed field
extends to \(E\). Lift the restriction on \(A\) to \(P\) and choose a
coordinate in the splitting whose value is the prescribed root.

Conversely, extend each of two maps on \(E\) agreeing on \(A[X]/(F)\)
to the finite product. Each extended map is an evaluation at one
coordinate followed by a map on \(P\). By transitivity for invariant
rings the latter maps differ by an element of \(G\). Equivariance lets
us absorb this element into the choice of coordinate. The resulting
single map on \(P\) sends the two chosen roots to the same value.
It therefore kills the radical of their difference, and the two maps
agree on \(E\).

When all residue fields of \(A\) are perfect, an \(A\)-algebra map
into an integral \(A\)-algebra inducing
bijections on such geometric points is subintegral. Surjectivity on
points gives a nil kernel by testing each algebraic closure of a
residue field. The image algebra is integral over \(A\) and all its
residue fields are perfect by algebraicity. Apply
`Descent.scalar_of_geometric` to this image inside the target and
pull back the scalar witnesses through the surjection. This verifies
the hypotheses of `Subintegral.algebra_lift` even for nonreduced
one-root algebras. For the perfectoid base the required perfectness
at every algebraic prime is [Descent.perfect_residue](../LocalPerfectoid/Questions/Q20/Residues.lean).

The Lean statements in `ScottishTwenty.Ordinary` are
`tuple_eq`, `subintegral_of_points`, `tuple_subintegral`, and `tuple_lift`.

## Algebraic collision ideals

Return to the perfectoid splitting ring P. Let T consist of the
tuples satisfying just the difference conditions. For the action
\((g z)_i=g(z_{g^{-1}i})\) we have \(E=T^G\). The ideals Kᵢⱼ = √(tᵢ−tⱼ)
are algebraic radicals. The [radical ideal theorem](Problem20Radical.md)
gives two essential facts. Products of radical ideals are intersections
and sums of radical ideals are radical. In particular
Kᵢⱼ ⊆ Kᵢₖ + Kₖⱼ. These properties hold without closedness.

The [finite decomposition](../LocalPerfectoid/Questions/Q20/AlgebraicCuts.lean)
expresses any compatible tuple as a sum of elementary tuples. For a
subset U of Λ an elementary tuple has a single value on U and is zero
off U. Its value must belong to Lᵤ, the intersection of Kᵢⱼ for i in
U and j outside U. This uses the distributivity of radical ideals
under finite sums and intersections.

## Primes avoiding p

Fix a prime q of A. Write J=√(qP).

First take x in J. Reducing the orbit polynomial at any prime over
q gives X^|G|. Every coefficient of the difference from X^|G| is
invariant and vanishes at such a prime, so it comes from q. Evaluating at x gives x^|G| in qP.
To polarize, work in the saturation of qP with respect to positive
integers. If a polynomial takes values in this ideal at all nonnegative
integers, then every coefficient belongs to it. Indeed F(2X)−2^j F(X)
removes a single monomial indexed by j and multiplies each other
coefficient by a nonzero integer. These factors can be removed by
saturation, so induction on the number of terms applies.
From x^(k+1) z in the saturation for all x,z in J, substitution of x+m y
and extraction of the linear coefficient gives (k+1)x^k y z there.
Remove k+1 by saturation and use J²=J
to reduce k+1 to k. Thus J lies in the saturation of qP.

Suppose that every tᵢ belongs to J. We claim that some positive integer
multiple of the root tuple belongs to qE. Add one extra index with value
zero to the root tuple.
Apply `Collision.on_finset` with K_ij=√(t_i−t_j), including that extra
index. Subtract the value at the dummy index from each elementary cut.
Constant cuts now give zero. A proper cut has coefficient in the
intersection L of its crossing ideals, and in J since all differences
of root values belong to J. Since the radical
ideal L∩J is idempotent, L∩J ⊆ JL. Write the coefficient as
\(\sum_r u_r v_r\) with \(u_r\in J\), \(v_r\in L\). A common positive
integer multiplies all the \(u_r\) into qP. The normalized cuts with
coefficients \(v_r\) belong to T, which puts this integer multiple
of the summand in qT. The original tuple has the same
property by addition. Summing its group translates puts an additional
factor |G| on the left and sends qT to qE.

### Applying the result to field-valued fibres

For an integral Swan A-algebra B and a prime q of A, take any b with b^m in qB.
By Mathlib's integral-over-an-ideal theorem there is a monic polynomial Q
annihilating b^(m+1), whose lower coefficients are all in q.
Use F = Q(X^(m+1)) X. This has positive degree even if Q is constant,
and every root x in any A-algebra P has x^((m+1) deg Q + 1) in qP.
No finite-generation hypothesis on B is involved.

Apply the uniform Swan completion theorem to A[T]/F and its symmetric
splitting cover. Translate the splitting list by the whole group,
acting by left multiplication on the group index. This produces the
equivariant tuple t of roots, each in the radical of qP.
The tuple lifting theorem gives an A-algebra map from the invariant
collision tuples to B carrying t to b. The horizontal tuple theorem
therefore shows n b is in qB for some positive integer n.

If p is outside q, the residue field at q inverts every positive
integer by the Tate unit argument. Localization commutes with radicals,
so the extension of q to B localized at A minus q is radical. Its
quotient is canonically the scheme-theoretic fibre at q.

Such a fibre is integral over a perfect residue field. Every finitely
generated subalgebra is finite, reduced, and thus finite étale.
After tensoring with any extension field, each of these finite
subalgebras remains reduced, and so does their union. This proves
reducedness over arbitrary field-valued points where p is nonzero.
The same argument upgrades reducedness over all residue fields to
geometric reducedness in Mathlib's sense and to reducedness over
every field-valued point, even for transcendental extensions.

## Primes containing p

Put H=√(pP). Every element of P has a p-th root modulo p by scaling
with a p-th power of a pseudouniformizer before applying integral
perfectoid Frobenius. A coefficient b in Lᵤ has a p-th root modulo H
which belongs to Lᵤ. In fact if b−xᵖ belongs to pP, then x belongs to
Lᵤ+H by radicality of the sum, so replace x by its Lᵤ-component.
Apply this to the elementary decomposition. The resulting compatible
tuple is a root modulo √(pT), since coordinatewise radical membership
descends by lying over from the finite product, integral over T.
See [CollisionRoot](../LocalPerfectoid/Questions/Q20/CollisionRoot.lean).

For an invariant tuple x, write N=|G|, m=vₚ(N), Q=p^m. Take a
pQ-th root y of x modulo √(pT). Its reduction is invariant by
uniqueness. The coefficient of degree N−Q in the product of X+g(y)
over all g in G is invariant and reduces to binom(N,Q)y^Q. Since
binom(N,Q) is prime to p, an integer multiple of this coefficient is
an invariant p-th root of x modulo √(pT). For an invariant element
whose power is divisible by p in T, taking the product of all
conjugates of this divisibility relation proves that another power
is divisible by p in E. This descends the congruence to √(pE)
without cancelling p. The argument is formalised in
[OrbitRoot](../LocalPerfectoid/Questions/Q20/OrbitRoot.lean) and
[VerticalTuple](../LocalPerfectoid/Questions/Q20/VerticalTuple.lean).

For any b in B apply the construction to a monic equation for b,
and evaluate the invariant root by the map E → B. Thus B/√(pB)
is perfect, including the zero-ring case.

Fix a prime q of A containing p. The ideal √(pB) is contained in qB.
If \(p\mid x^n\) for \(n\ge1\), choose t in A with \(t^{p^r}\)
associated to p for \(p^r\ge n+1\). Thus t lies in q and t^(n+1) divides x^n. Swan
division gives x in tB. This uses the compatible roots of a unit
multiple of p and works even with zero divisors.

Modulo √(pB), each image of a generator a in q has a p-th root
coming from q. This follows from the perfectoid base approximation
and radicality of q. By perfectness of B/√(pB), sums and multiples
of such generators still have roots coming from qB. Thus if xᵖ
belongs to qB, uniqueness of the root modulo √(pB) gives x in qB.
This proves that qB is radical and hence that the fibre is reduced.
See [VerticalRadical](../LocalPerfectoid/Questions/Q20/VerticalRadical.lean).

## Ordinary completion and converse

For a finite B the fibre calculation proves formal unramifiedness
by the fibre criterion for differentials. The
[ordinary completion criterion](Problem20Unramified.md) now gives
perfectoidness for the separated completion of B in its module
topology. Conversely a finite unramified algebra is an open quotient
of a complete Hausdorff perfectoid Tate ring. If B is reduced, the
kernel of that presentation is radical. By
[RadicalSwan](../LocalPerfectoid/Questions/Q20/RadicalSwan.lean),
B and every further reduced quotient are Swan-seminormal. Neither
the kernel nor the ideals in the proof of the fibre criterion need
to be closed.
