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

For a Swan-seminormal $B$ which is finite over $A$, this leaves only
the unramifiedness question. For a Hausdorff module topology the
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
