# Ordinary completions of finite algebras over perfectoid Tate rings

Let $A$ be a complete Hausdorff perfectoid Tate ring at $p$, and let
$B$ be any finite $A$-algebra, with its module topology. This topology
may be non-Hausdorff. Write $\widehat B$ for the separated completion.

The [ordinary completion theorem](../LocalPerfectoid/Questions/Q20/UnramifiedCriterion.lean)
gives the following equivalence.

$$\widehat B\text{ is perfectoid at }p
\quad\Longleftrightarrow\quad
\Omega_{B/A}=0\quad\text{and}\quad\sqrt{(0)}\subseteq\overline{\{0\}}\text{ in }B.$$

If $B$ is reduced, this is purely algebraic. It is equivalent to
reducedness of every fibre $B\otimes_A\kappa(\mathfrak p)$, over
**all** primes of $A$. Indeed the residue fields are perfect, a finite
reduced algebra over a perfect field is étale, and vanishing of the
finite module of differentials can be tested on the fibres.

For a Swan-seminormal $B$ which is finite over $A$, [the fibre theorem](Problem20Fibres.md)
now proves unramifiedness without further assumptions. For a Hausdorff module topology the
[closed conductor theorem](Problem20Ordinary.md) implies the answer is
affirmative. The [general uniform completion theorem](../LocalPerfectoid/Questions/Q20/SwanGeneral.lean)
continues to apply even if the Swan algebra is infinite over $A$.

## Necessity

Nilpotents of $B$ must map to zero in $\widehat B$ by reducedness,
so they lie in the closure of zero.

### Finite algebras and unramifiedness

A necessary condition for perfectoidness of the ordinary separated
completion is algebraic unramifiedness, even if the finite-module topology
is not Hausdorff. Let A be a complete Hausdorff Tate ring and B a finite
A-algebra with its module topology. Suppose the separated completion of B
is perfectoid at p. Then Ω(B/A) vanishes and all algebraic fibres are
reduced. There is no projectivity assumption, nor does A need to be
perfectoid for this implication.

Otherwise the finite A-module Ω has a simple quotient λ with target A/m
for a maximal ideal m. This field is Hausdorff since m is closed in A.
The pairing F(x,y) = λ(x dy) is jointly continuous by finite generation
and the module topology. For any open additive subgroup U of A/m there is
an n such that pⁿF(B°,B°) lies in U. Indeed B° is bounded by uniformity
of the completion and p is topologically nilpotent, so we can multiply
the two inputs separately by sufficiently high powers of p.

This containment descends from n+1 to n. Every y in B° lies in the closure
of the sums zᵖ + p h with z,h in B°, by density of B° in the power-bounded
subring of the completion and perfectoidness. But

    pⁿ F(x,zᵖ + p h) = pⁿ⁺¹ F(x zᵖ⁻¹,z) + pⁿ⁺¹ F(x,h).

Thus F(B°,B°) lies in U, since open additive subgroups are closed. Varying
U gives F(B°,B°) = 0. Scaling by a pseudouniformizer of A shows F = 0 and
hence λ = 0, a contradiction. Base change of formal unramifiedness now
shows that every algebraic fibre is reduced.

Lean declarations in ScottishTwenty.Ordinary, module Necessary, are
closure_frobenius, unramified_of_completion and reduced_fiber_of_completion.

## Sufficiency

We construct a continuous open surjection from a complete perfectoid
Tate ring $P$ onto every finite unramified $B$. Here unramified means
$\Omega_{B/A}=0$ since the algebra is of finite type. The construction
does not require a finite presentation, flatness, reducedness, or a
Hausdorff topology on $B$. It is formalised in
[UnramifiedPresentation](../LocalPerfectoid/Questions/Q20/UnramifiedPresentation.lean).

### Finite unramified algebras as quotients of monic systems

Let B be a finite algebra over A with Ω(B/A)=0. A finite list bᵢ spanning
B as a module gives a surjection P=A[X₁,…,Xₙ]→B with kernel I. Exactness
of the conormal sequence gives polynomials Gᵢ in I whose gradients at b
are the standard basis vectors. Write bᵢ²=Lᵢ(b) with Lᵢ linear. Choose
m at least the total degrees of all Gᵢ and put

  Fᵢ = Gᵢ + Xᵢᵐ(Xᵢ²−Lᵢ)²,      d=m+4.

Then Fᵢ−Xᵢᵈ has total degree less than d and the Jacobian at b is still
the identity. The quotient D=P/(Fᵢ) maps onto B by a map q. The monic
basis lemma makes D finite free over A.

Write T=D⊗ₐD and let J be the kernel of multiplication followed by q.
Let N be the T-span of Δᵢ=Xᵢ⊗1−1⊗Xᵢ. Subtracting the evaluations of
Fᵢ on the two copies of the variables gives ∑ⱼ cᵢⱼ Δⱼ=0, with
cᵢⱼ≡δᵢⱼ modulo J. The divided differences giving these coefficients
are constructed by polynomial induction using the product rule.
Thus N=JN. Nakayama supplies e∈1+J annihilating N, so multiplication
and q take e to 1 and (x⊗1)e=(1⊗x)e for every x∈D. No finite
presentation or projectivity of B enters this construction.

This is implemented in `Ordinary.jacobian_relations` and
`Ordinary.jacobian_data`.

### A finite free envelope from monic equations

For a finite index set consider the equations Fᵢ = Xᵢᵈ − Qᵢ over
an arbitrary commutative ring, where each Qᵢ has total degree below d.
Then the quotient by the Fᵢ is free on the monomials with all exponents
below d. Spanning follows by replacing one factor Xᵢᵈ by Qᵢ and using
induction on the total degree.

For independence, construct for each n a linear endomorphism g of the
polynomial ring fixing those monomials and sending P Xᵢᵈ and P Qᵢ
to the same polynomial for every P of degree below n. Start with
the identity for n = 0. To pass from n to n+1, define the new map
on monomials M divisible by Xᵢᵈ, with deg M ≤ n+d, by applying the old
map after one reduction. The result is independent of i. Indeed if
M = H Xᵢᵈ Xⱼᵈ with i ≠ j, the old map identifies either result with
g(H Qᵢ Qⱼ), since H Qᵢ and H Qⱼ have degree strictly below n.
The new map therefore agrees with the old one below degree n+d
and has the required property. In a putative relation among the
specified monomials, choose a representation of that relation as
a sum ∑ Pᵢ Fᵢ and choose n above all the degrees of the Pᵢ. Applying
the endomorphism kills the sum and fixes the relation, giving
independence. This is the proof in `MonicDiamond`, `MonicNormal`
and `MonicBasis`.

### Extending the trace through a subintegral enlargement

Let A be Swan-seminormal with perfect residue fields, D a finite free
A-algebra and D → S subintegral, for instance its Swan seminormalization.
D may have nilpotents. Then Tr(D/A) extends to an A-linear map S → A
preserving integrality over every base subring. On each geometric fibre
one fixed list of characters computes the trace of every element of S.

Over an algebraically closed field K, the trace on the geometric fibre of D
is the sum over the geometric points repeated with multiplicity equal to the
dimension of their local Artin rings. This uses Tau Ceti's Artinian
characteristic polynomial calculation. Each such character extends uniquely
to S. If two lists of characters S → K have equal sums on D, their sums agree
on S. Indeed distinct characters on S have distinct restrictions to D, which
as multiplicative characters are linearly independent. Thus the coefficient
of each character in the sum is determined in K, even when the characteristic
divides its multiplicity.

Take the product of the algebraic closures of all the residue fields of A,
using the same number of characters on each fibre, the free rank of D.
The resulting characters S → C land in the integral closure C of A in the
product. Their sum on D is the image of the trace in C. At any two geometric
points of C with common restriction to A the sums agree on D and hence
on S. Geometric descent along the injective integral map A → C now puts
the sum in A. This gives the desired linear map. Integrality follows from
integrality of every summand and injectivity of A → C. Every geometric
point of A lifts to C, giving the simultaneous character formula.

The Lean declarations are ScottishTwenty.Ordinary.sum_lift, enumerate_trace,
enumerate_over, trace_descend and trace_lift in TraceLift.lean.

### Interpolation on the diagonal

Take the finite free algebra $D$, the surjection $q:D\to B$ and the
tensor $e=\sum_i a_i\otimes b_i$ constructed above. Write
$z=\sum_i a_i b_i$ so $q(z)=1$. Let $j:D\to S$ be the actual
Swan seminormalization and $\tau:S\to A$ the extended trace.
For $x\in S$ set

$$L(x)=\sum_i a_i\,\tau(j(b_i)x)\in D.$$

The diagonal tensor condition implies $L(j(d)x)=dL(x)$ for all $d$.
It also gives $L(1)=z$. Indeed if $v_k,\ell_k$ are a basis and dual
basis of $D$, then

$$
\sum_i a_i\operatorname{Tr}(b_i)
=\sum_{i,k}a_i\ell_k(v_k b_i)
=\sum_{i,k} v_k a_i\ell_k(b_i)=z.
$$

We next have $j(L(x))=j(z)x$. Test this in any algebraically closed
field $K$ along $u:S\to K$, which suffices by reducedness of $S$.
Compute the trace by the fixed list of characters $v:S\to K$ above
$u|_A$. In $u(j(L(x)))$ the weight of $v(x)$ is

$$\sum_i u(j(a_i))v(j(b_i)).$$

It vanishes unless $u j=v j$, by applying the two characters to the
diagonal tensor condition. In the remaining case the two characters
agree on $S$ by subintegrality. Thus the sum equals $u(x)$ times its
value at $1$. This proves the assertion including when a multiplicity
is zero in $K$.

Combining the two identities gives an equality **in $D$**,

$$L(x)L(y)=L(j(L(x))y)=L(j(z)xy)=zL(xy).$$

See [TraceDiagonal](../LocalPerfectoid/Questions/Q20/TraceDiagonal.lean),
[TracePoints](../LocalPerfectoid/Questions/Q20/TracePoints.lean) and
[Interpolate](../LocalPerfectoid/Questions/Q20/Interpolate.lean).

### Continuity of interpolation

The neighborhoods defined by the integral lattice S⁺ are πⁿS⁺.
An A-linear functional carrying S⁺ to elements integral over A° maps
these neighborhoods into πⁿA° since A° is integrally closed in A.
This proves continuity over any uniform Tate base. The map A → S
is continuous by the opposite lattice inclusion, and D → S is
continuous in the module topology whenever A → D → S is a tower.
The three assertions are proved in `InterpContinuous`.

### Completing and taking the quotient

Take $P$ to be the separated uniform completion of $S$. It is perfectoid
by the uniform completion theorem. The map $L$ is continuous for the
integral lattice topology on $S$ and the finite module topology on $D$.
Since $D$ is finite free, it is complete and Hausdorff. Thus the additive
map extends to $T:P\to D$. The product formula passes to this extension
by density. Now $g=qT:P\to B$ is a ring map since $q(z)=1$. Its composite
with $D\to P$ is $q$ because $L(j(d))=dz$. This composite is an open
surjection by the module topology. Continuity of $D\to P$ therefore makes
$g$ open at zero and hence open everywhere. Passing through $D$ avoids
any appeal to uniqueness of limits in $B$.
See [LiftThrough](../LocalPerfectoid/Questions/Q20/LiftThrough.lean).

Put $I=\ker g$. The open quotient is complete as a topological group,
and the map $P\to\widehat B$ is surjective with kernel $\overline I$.
By openness, its kernel is the inverse image of the closure of zero
in $B$. Thus the condition on nilpotents gives
$\sqrt I\subseteq\overline I$, so $\overline I=\overline{\sqrt I}$.
The [radical quotient theorem](../LocalPerfectoid/Questions/Q20/Applications.lean)
makes $P/\overline{\sqrt I}$ perfectoid. The resulting continuous
bijection to $\widehat B$ is a homeomorphism by open mapping.
See [OpenQuotient](../LocalPerfectoid/Questions/Q20/OpenQuotient.lean).

## Absolutely integrally closed bases

Let every monic polynomial over $A$ split into linear factors. The
[algebraic theorem](../LocalPerfectoid/Questions/Q20/SwanUnramified.lean)
states that every finite Swan-seminormal $A$-algebra $B$ is unramified.
This holds for arbitrary commutative rings $A$. If $B$ is local then the
structure map is surjective. Consequently when $A$ is also a complete
Hausdorff perfectoid Tate ring, the ordinary separated completion of $B$
is perfectoid without a Hausdorff assumption on $B$.

First take a local finite Swan algebra $S$ over an absolutely integrally
closed ring $R$. The valuation argument below shows that two maps to
any field which agree on $R$ coincide. The conductor argument gives
surjectivity. We then pass to localizations of an arbitrary finite Swan
algebra.

### Distinct geometric branches cannot coalesce

Suppose two maps f,g from S to a field K agree on R but differ
on S. Write h for their common restriction. Choose a valuation on K
with valuation ring containing f(S) such that the induced map from S
to that valuation ring is local. For any x in S, a split equation
shows that g(x)=f(a) for some a from the base. Then x-a is killed by
g, so is a nonunit. Consequently f(x)-g(x) is in the maximal ideal
of the valuation ring. This argument only needs S to be local. It
requires neither R local nor K algebraically closed.

Choose additive valuation notation. For a fixed finite list of module
generators b_i of S over R, let δ be the minimum valuation of
f(b_i)-g(b_i). It is finite and strictly positive. For all y in S,

    v(f(y)-g(y)) ≥ δ,

by the triangle inequality. Choose b attaining δ and a split monic
relation ∏_i (b-a_i)=0, with all a_i in R. Partition its labels into
U, on which v(h(a_i)-f(b))>δ, and the complement V. Then f(b)
comes from U, g(b) from V, and for i in U, j in V we have
v(h(a_i-a_j))≤δ. Let c be the product of all these differences.
Choose N greater than the number of factors and a in R with a^N=c.
Consequently h(a) is nonzero of valuation strictly below δ.

In S put u=∏_{i in U}(b-a_i), w=∏_{j in V}(b-a_j). Then uw=0,
f(u)=0 and g(w)=0. Every prime containing u and w contains at least
one difference a_i-a_j from the indicated product, hence a. Thus
a^M=x+y with x a multiple of u, y a multiple of w, M>0. We have
xy=0, f(y)=h(a)^M and g(y)=0. For d=2M−1 one has

    y^d = a^(M(d-1)) y,       M(d-1) = (M-1)(d+1).

Swan division therefore gives t in S with a^(M-1) t = y. Evaluating
gives f(t)=h(a), g(t)=0. This contradicts the bound defining δ.
The argument allows arbitrary-rank valuations, nonreduced initial
bases and repeated or unused roots of the split relation.

### The subintegral case without localization

Let A be absolutely integrally closed and B a finite Swan-seminormal
A-algebra. Write j for the structure map. Suppose that maps from B
to an algebraically closed field which agree on A coincide.
Then j is surjective, even if j has a kernel.

In fact, given primes P,Q in B with j⁻¹P ⊆ j⁻¹Q, we have P ⊆ Q.
Embed B/Q into an algebraically closed field K. By integrality its
restriction to A lifts along A→B/P to a map B/P→K. Thus the map
through B/Q kills P, as asserted.

Let J be the conductor, the ideal of x in B satisfying xB ⊆ j(A).
If j is not onto, choose a minimal prime q over j⁻¹J and a prime P
over q containing J. For b in B, a split monic relation gives a scalar
c in A with y=b−j(c) in P. Some j(t)yᵐ, t outside q, belongs to J.
Otherwise there would be a prime Q containing J disjoint from all these
products. Then j⁻¹Q ⊆ q, with equality by minimality, so P ⊆ Q and
y belongs to Q, a contradiction.

Putting d=m+1 gives (j(t)y)ᵈ in J, hence equal to j(u) for some u in A.
Choose a in A with a²ᵈ=u. Then a belongs to q, since j(a)²ᵈ belongs
to P. The inequality 2d ≥ d+1 and Swan division in B give j(t)y=j(a)z
for some z in B. Thus each b satisfies

    t b = c' + a z,       t outside q, a in q,

where scalars on the right are mapped by j.

For clarity, the formal proof performs the resulting Nakayama argument
by eliminating a finite spanning family one generator at a time.
Suppose rB ⊆ j(A) + A x + N with r outside q. Apply the relation
above to x, then write rz = u + v x + w with w in N. We get

    (rt − av)x = rc' + au + aw.

Since s=rt−av is outside q, we have srB ⊆ j(A)+N with sr outside q.
Starting with r=1 and removing all generators gives an element of
j⁻¹J outside q, a contradiction.

### Local reduction over an absolutely integrally closed ring

Let every monic polynomial over A split into linear factors. If B is
module-finite over A, q is a prime of B and p its contraction, then B_q
is finite over A_p. In fact let P be the image of A_p ⊗_A B in B_q.
Every b outside q satisfies a relation ∏(b−a_i)=0 with a_i in A.
For a_i in p the corresponding factors are units in B_q. Cancel those
factors in B_q. The remaining relation is an equality in P, where
all surviving a_i are units. If b belonged to a maximal ideal of P,
none of the remaining factors could belong to it, contradicting this
equality. Thus b is invertible in P, so P=B_q. This proves finiteness
for empty residual products too, with no injectivity assumption.
The proof in `ScottishTwenty.Ordinary.finite_at_prime` combines the
cancellations and maximal ideal argument by induction.

Swan seminormality passes to B_q and absolute integral closedness to
A_p. A surjectivity theorem for finite Swan-seminormal local algebras
over absolutely integrally closed local rings therefore gives
surjectivity of A_p → B_q. As A_p is formally unramified over A,
so is B_q, for all q. Locality on the source gives formal
unramifiedness of B over A. This reduction is
`ScottishTwenty.Ordinary.aic_unramified_of_local`.

The proofs are in [NoCollision](../LocalPerfectoid/Questions/Q20/NoCollision.lean),
[AICFibre](../LocalPerfectoid/Questions/Q20/AICFibre.lean),
[AICDescent](../LocalPerfectoid/Questions/Q20/AICDescent.lean),
[SwanLocalization](../LocalPerfectoid/Questions/Q20/SwanLocalization.lean),
[AICFinite](../LocalPerfectoid/Questions/Q20/AICFinite.lean) and
[AICUnramified](../LocalPerfectoid/Questions/Q20/AICUnramified.lean).

For an arbitrary complete Hausdorff perfectoid Tate ring $A$ the
[Hausdorff criterion](../LocalPerfectoid/Questions/Q20/HausdorffCriterion.lean)
also gives an algebraic equivalence on finite $A$-algebras $B$ with
Hausdorff module topology. Such a $B$ is Swan-seminormal if and only if
it is reduced and unramified over $A$. This follows by combining the
ordinary completion criterion with the closed conductor theorem.
The [finite presentation theorem](Problem20FinitePresentation.md)
now upgrades this conclusion to étaleness whenever the finite algebra is
finitely presented. The same note proves the ordinary completion theorem
over bounded products of fields with the indicated norm bounds.
The [general fibre argument](Problem20Fibres.md) proves automatic
unramifiedness and the converse for reduced finite algebras even when
the module topology is non-Hausdorff.
