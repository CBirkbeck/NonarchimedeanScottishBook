# Problem 9. Finite étale ascent and descent on the analytic locus

**Theorem.** Suppose $A$ is an analytic Huber ring and
$B/A$ is finite étale with the finite-module topology. If $A$ is stably
uniform then $B$ is stably uniform. If $B$ is faithfully flat over $A$,
the converse holds too. This includes Tate rings. No hypothesis of
noetherianity, completeness or a perfectoid ground field is needed.
We first work with complete Hausdorff rings. Section 5 removes that
assumption for the completed rational rings in the question.

The [Lean ascent theorem](../LocalPerfectoid/Questions/Q09/AnalyticAscent.lean) covers analytic Huber rings, including incomplete and nonseparated presentations. The [Lean descent theorem](../LocalPerfectoid/Questions/Q09/AdicDescent.lean) holds for arbitrary Huber pairs. Section 6 gives the verified binary proof. The stronger full Koszul assertion for the original unaugmented graph in §§2–3 remains a mathematical argument for review.

**Ascent with a splitting cover.** [SplitAscent.lean](../LocalPerfectoid/Questions/Q09/SplitAscent.lean) proves stable uniformity of a Tate ring $B$ from finitely many continuous homomorphisms $e_i:B\to D_i$ to stably uniform Tate rings with continuous $B$-linear maps $r_i:D_i\to B$ and $\sum_i r_i(1)=1$. On every rational localization the image of the power-bounded set under multiplication by $r_i(1)$ is bounded. Indeed the localization of $r_i$ applied to the image of a power-bounded element gives precisely this multiple. A fixed power of a pseudouniformizer clears the bound, and summing over $i$ gives uniformity.

[SplittingCover.lean](../LocalPerfectoid/Questions/Q09/SplittingCover.lean) applies this to a faithfully flat projective $A$-algebra $D$ with the module topology that is known independently to be stably uniform. Suppose $B\otimes_A D\simeq D^n$ as $A$-algebras and $B$ has the module topology. Extend the splitting $D\to A$ linearly to $B\otimes_A D\to B$. Its restrictions to individual coordinates give the $r_i$, and the components of $B\to D^n$ give the $e_i$. The module topologies give continuity directly. This does not presume that arbitrary finite étale splitting algebras are stably uniform.

**Nonsplit covers in positive characteristic.** [PerfectAscent.lean](../LocalPerfectoid/Questions/Q09/PerfectAscent.lean) proves the result over a complete Hausdorff perfect Tate ring of characteristic $p$. For a finite étale algebra $B$ over a perfect base, set $S=B^p$. The base maps into $S$, so $B/S$ is finite and formally unramified. On $B\otimes_S B$ the $p$-th power of $z$ is $\mu(z)^p\otimes1$, where $\mu$ is multiplication. The separability idempotent is fixed by this power and maps to one, hence equals one. Its defining equation gives $1\otimes b=b\otimes1$. Thus $S\to B$ is a finite ring epimorphism and is surjective. Smoothness over the reduced base gives injectivity of Frobenius. The module topology gives completeness and separatedness, and the theorem for perfect Tate rings gives stable uniformity on all rational localizations.

[PerfectRetract.lean](../LocalPerfectoid/Questions/Q09/PerfectRetract.lean) proves a further case. Suppose $A\to D$ has a continuous $A$-linear retraction, with $D$ such a perfect ring. Apply the preceding argument to $D\otimes_A B$ with the finite $D$-module topology. The induced $B$-linear retraction to $B$ is continuous. Indeed on a finite free presentation, continuity reduces to checking each coordinate, where it follows by expanding the corresponding tensor as a finite sum. Apply continuous summand descent. This does not require flatness of $D/A$ or a splitting of the cover over $D$.

The following argument refines the [analytic draft](review/Problem9Analytic.md).
The [Lean counterexample](../LocalPerfectoid/Questions/Q09/NineMain.lean)
to the unrestricted question has nonanalytic base. The ascent argument
below applies only in the analytic case. In particular the words
“finite étale” alone cannot justify it.

The point is to treat rational inequalities on **the extension**. Proving
uniformity after restricting $B$ to rational opens of $A$ alone would miss
these inequalities. We prove the stronger assertion that the usual graph
equations on $B$ have closed ideal and acyclic Koszul complex in positive
degrees.

## 1. Cutting a branch by the unit disc

The following [Lean theorem](../LocalPerfectoid/Questions/Q09/BranchQuotient.lean)
strengthens the branch argument. Let $R$ be a uniform Tate ring and
$P\in R^\circ[T]$ have a coefficient equal to one. Suppose $P(b)=0$
and $P'(b)$ is a unit in $R$. Then the algebraic quotient
$R\langle T\rangle/(T-b)$ with its quotient topology is uniform.
If $R$ is complete Hausdorff then multiplication by $T-b$ is a closed
embedding. The leading coefficient may be a nonunit and other roots
may be multiple.

**Integral projections.** For each $N$, multiplication by $P$ on
polynomials of degree less than $N$ has an integral left inverse $L_N$.
Indeed, after reduction at any maximal ideal of $R^\circ$, let $j$ be
the first nonzero coefficient of $P$. Rows $j,\ldots,j+N-1$ of the
multiplication matrix give a triangular minor with diagonal entry $P_j$.
Thus the corresponding determinants generate the unit ideal. Combine
the adjugates with weights from a unit ideal identity. This defines
$L_N$ on all polynomials, compatibly with base change. Put
$D_N=1-P L_N$. The [matrix proof](../LocalPerfectoid/Questions/Q09/Branch.lean)
gives the same integral estimates for all $N$.

**One denominator for every power.** Write $P=(T-b)Q$. Then
$Q(b)=P'(b)$ is invertible. Choose $m$ so that
$E=\pi^m Q/Q(b)$ is integral, for a pseudouniformizer $\pi$.
If $x^n=f(b)$ for $n>0$ and $f$ integral, then
$$
  (f-x^n)E=Pq
$$
for some polynomial $q$ over $R$. Choose $N>\deg q$. Both $D_N E$
and $x^n D_N E=D_N(fE)$ are integral. For each coefficient $a$ of
$D_N E$, the power $(xa)^n=(x^n a)a^{n-1}$ is power-bounded. Therefore
$xa$ is power-bounded. The polynomial $xD_N E$ is integral and evaluates
to $\pi^m x$ at $b$. In particular the denominator is independent of
$x$, $f$ and $n$. See [RootBound.lean](../LocalPerfectoid/Questions/Q09/RootBound.lean).

**The topology.** Uniformity makes $R^\circ$ a ring of definition.
Its integral series have open bounded image $D$ in the quotient.
A constant belongs to $D$ precisely when it belongs to $R^\circ[b]$.
Indeed, in an expression $x=h+(T-b)q$ with $h$ integral, approximate
$q$ by a polynomial closely enough that $x-(T-b)q_{\rm poly}$ is
still integral. This polynomial evaluates to $x$. For a power-bounded
constant $x$, some positive power of $\pi x$ belongs to $D$, so
$\pi^{m+1}x\in D$ by the preceding paragraph. The constants are dense
and the power-bounded subring is open. The same bound therefore holds
on the entire power-bounded subring since $D$ is closed.

For strictness, take any open additive subgroup $U$ of $R$ and choose
an open subgroup $V$ with $V R^\circ\subseteq U$. If the coefficients
of $Pg$ belong to $V$ for a polynomial $g$, the inverse $L_N$ for
$N>\deg g$ gives all coefficients of $g$ in $U$. Both conditions are
clopen, so the implication persists for restricted series. Thus
multiplication by $P$ induces the original topology. This descends to
the factor $T-b$ and gives the closed embedding by completeness and
separatedness. See [Strict.lean](../LocalPerfectoid/Questions/Q09/Strict.lean).

[BranchUniform.lean](../LocalPerfectoid/Questions/Q09/BranchUniform.lean)
proves the bound directly on completed rational localizations as well.
[BranchFamily.lean](../LocalPerfectoid/Questions/Q09/BranchFamily.lean)
allows a nontrivial denominator on a previous uniform chart and proves
the simultaneous result for any finite family of such roots with
denominator one. No step of this branch argument requires a spectral
formula, compactness of the Berkovich spectrum or a field extension.

## 2. Local regularity of the actual graph equations

Fix a rational datum $g,f_1,\ldots,f_m$ on $B$. They generate the unit
ideal because every open ideal in an analytic ring is the unit ideal.
We may include $g$ among the $f_i$ for the rational chart. Alternatively,
to retain the original Koszul complex if only the whole tuple generates
one, choose $q=c_0g+\sum c_i f_i$ in the next paragraph.

Pass to a rational Tate chart of the base, and use $A,B$ temporarily for
its rings $A_U,B\otimes_A A_U$. The latter is complete uniform by finite
étale ascent of ordinary uniformity
([Kedlaya–Liu, Proposition 2.8.16(b)](https://arxiv.org/abs/1301.0792)).
Fix a topologically nilpotent unit $\varpi$ of the base and write
$q=\varpi^k=c_0g+\sum c_i f_i$ with all $c_i$ power-bounded by taking $k$
large. First adjoin $X$ with $gX=q$, then the $T_i$ with $gT_i=f_i$.
After the first equation $g$ is invertible.

At each point of the base we can refine by a rational neighbourhood on
which each of these successive multiplications is a closed embedding
and each quotient is complete uniform. Here are the choices.

1. Separate the constant rank pieces by idempotents, omitting rank zero.
   The fraction field of the support quotient is infinite because the
   powers of $\varpi$ have distinct values. Over it the finite étale
   fibre has an element separating all geometric points, by avoiding a
   finite union of proper linear subspaces. Clearing a denominator gives
   such an $a\in B$.
2. Put $\delta=\varpi^N a+\varpi^L$, $g'=g+q\delta$. Choose $N$ large to
   separate the values of $g'$ and then $L$ large to make each nonzero.
   Only finitely many powers are forbidden at each step. Ensure $\delta$
   is topologically nilpotent. Substitution $X\mapsto X/(1+\delta X)$
   carries $g'X-q$ to $(gX-q)/(1+\delta X)$, with inverse obtained by
   changing the sign. On the original quotient $g'/g=1+\delta X$ and
   its inverse are power-bounded.
3. After inverting $\det(g')$ on a rational neighbourhood, take
   $b_0=q/g'$ and $b_i=f_i/g'+\varpi^{N_i}a$. Choose $N_i$ large to
   separate the values of each $b_i$ while keeping each translation
   power-bounded. The first quotient can be written using $T-b_0$.
   Each later equation is, up to a unit, a rescaling and translation
   of $T-b_i$. These are automorphisms of the restricted series rings
   since both directions send the variable to a power-bounded element.
4. Invert the discriminants of the characteristic polynomials of the
   $b_i$ on the base. Inverting any of these nonvanishing determinants
   only requires imposing $|\varpi|^j\le |d|\ne0$ for suitable $j$.
   For each polynomial choose a coefficient maximal in value at the
   original point. Adjoin the ratios of all coefficients to it. The
   monic coefficient makes this a rational localisation and the chosen
   coefficient a unit. Dividing by it gives a polynomial as in §1,
   including the Bézout relation by the discriminant formula.

All these polynomial identities and bounds survive further rational
base restriction and passage through preceding stages. The $b_i$ are
roots by Cayley–Hamilton. Thus §1 applies inductively, even on all
intersections of the refined charts. Adjoining the unused variables
preserves strict exactness by bounded lifting of null sequences.

### Local regularity in Lean

[The neighbourhood theorem](../LocalPerfectoid/Questions/Q09/Neighbourhood.lean)
uses a direct variant of the preceding construction. No decomposition of
the base into constant-rank pieces is necessary. Here the base is complete
Hausdorff Tate. Write $\mathfrak p$ for the support of the point and
$K=\kappa(\mathfrak p)$. All choices of $\delta$ and the **common**
translation $u$ are made in $B$, by
[avoiding finitely many coincidences](../LocalPerfectoid/Questions/Q09/Perturb.lean)
of values at geometric points of the finite étale fibre.

To [spread out](../LocalPerfectoid/Questions/Q09/FibreRelation.lean)
invertibility of $g'$, the module $B/g'B$ has zero fibre. Nakayama gives
$w\notin\mathfrak p$ and $z\in B$ with $g'z=w$. Each of $qz$ and
$f_i z+wu$ generates the fibre. For any such $b$ put $n=\dim_K B_K$.
The quotient by the span of $1,b,\ldots,b^{n-1}$ again has zero fibre.
Thus some multiple of $b^n$ by a scalar outside $\mathfrak p$ is in that
span. This gives $F\in A[T]$ with $F(b)=0$ and leading coefficient
outside $\mathfrak p$. In the fibre $F$ is a nonzero scalar times the
separable characteristic polynomial. Applying the same cokernel argument
to $F'(b)$ produces $y\in B$ with $F'(b)y=c\notin\mathfrak p$ for a
base scalar $c$. This also handles a zero fibre, with empty spanning family.

Replace $F$ by $F(wT)$ and select a coefficient of maximal value at the
given point. [One rational neighbourhood](../LocalPerfectoid/Questions/Q09/Normalization.lean)
inverts $w$, all the scalars $c$ and all selected coefficients, and
bounds the ratios for all polynomials. Its denominator is their product.
For each polynomial multiply all its coefficients by the complementary
product to form the numerators, and add a high power of the pseudouniformizer
to ensure admissibility. Continuity of the valuation is enough for this
last choice, including in higher rank.

The [disc automorphisms](../LocalPerfectoid/Questions/Q09/Coordinates.lean)
and [successive quotients](../LocalPerfectoid/Questions/Q09/LocalSteps.lean)
now give closed embeddings and uniform quotients in every complete
Hausdorff uniform Tate realization of these bounds. In particular the
equations in the conclusion use the original $g$ and $f_i$.

Write $F_i=gT_i-f_i$, $F_0=gX-q$. The enlarged Koszul complex resolves
its complete uniform quotient by the preceding injectivity assertions.
The old complex on $F_1,\ldots,F_m$ is a retract. Include the old generators
and send
$$
 X\longmapsto c_0+\sum c_iT_i,\qquad
 e_0\longmapsto\sum c_i e_i,\qquad e_i\longmapsto e_i\quad(i>0).
$$
This respects the differential and converges. On degree-zero quotients
these maps are inverse since $g$ is a unit there and
$g(X-c_0-\sum c_iT_i)=0$ in the larger quotient. Hence the original
complex has zero positive homology and its algebraic quotient has the
complete uniform topology. In particular the old ideal is closed.

## 3. Descent to the original base

Choose finitely many of the rational neighbourhoods of §2 covering the
base. A finite rational Tate cover exists since for an ideal of definition
$I$ in a ring of definition, $IA=A$. Take the loci where one of its
generators is maximal. The local choice of $q$ can vary on this cover
because we have eliminated $X$.

For clarity, the open mapping theorem used here holds also on this
analytic base. For a continuous surjection $u:M\to N$ of complete
metrizable Hausdorff linearly topologised additive $A$-modules and an
open subgroup $W\subset M$, the closed subgroups
$\{y:I^n y\subset\overline{u(W)}\}$ cover $N$ by continuity of scalar
multiplication at each lift. One is open by Baire. Write
$1=\sum a_j s_j$ with $s_j\in I^n$. Intersect the inverse images of
that subgroup under the $a_j$ to see that $\overline{u(W)}$ contains
a neighbourhood of zero. Successively lift with errors tending to zero
using a decreasing basis of open subgroups inside $W$. Completeness and
closedness of $W$ remove the closure. Also continuous ring maps out of
an analytic ring preserve bounded sets. For a bounded set $E$ take $n$
with $I^n E$ mapping into a bounded open subring $D$ of the target, then
the image of $E$ lies in $\sum a_jD$.

For a base intersection $U$ write $B_U=B\otimes_A A_U$ and
$R_U=B_U\langle T_1,\ldots,T_m\rangle$. The augmented Čech complex of
$B_U$ is strictly exact. Indeed $B$ is finite projective and one applies
[Kedlaya, *Sheaves, stacks, and shtukas*, Theorems 1.2.13 and 1.3.4](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/bhatt%2B.pdf)
on the base and its rational intersections, then open mapping onto closed
kernels. Strict exactness persists for the $R_U$ by lifting null families
coefficientwise. For a nonnormed topology one lifts each coefficient
inside the deepest available member of a fixed decreasing neighbourhood
basis, with zero lifted to zero.

Take the bounded double complex of the unaugmented alternating Čech
complex with coefficients in the Koszul complex of the $F_i$ over $R_U$,
in nonpositive cohomological degrees. Computing Čech first leaves just
the global Koszul complex over $B\langle T\rangle$. Computing Koszul
first leaves just the Čech complex of the local algebraic quotients by
§2. In particular the global positive Koszul homology vanishes, and
restriction identifies the global algebraic quotient with the kernel
of the first Čech difference on local quotients. The degree-zero map
is restriction since the two comparison maps are the natural augmentations.

The ideal is closed as the kernel of the map into the product of local
quotients. Open mapping identifies the quotient topology with the induced
topology on compatible tuples. This quotient is the completed rational
ring. Indeed $g$ is invertible by the unit ideal identity, the $f_i/g$
are power-bounded, and substitution gives the inverse to the canonical
map to the completed rational localisation. The power-bounded elements
are bounded by the topological embedding into a finite product of uniform
Tate rings. This proves ascent.

### Binary version for Tate rings

For a Tate base one can choose $q$ globally and retain the extra
equation throughout descent. [Binary descent](../LocalPerfectoid/Questions/Q09/DescendSteps.lean)
works for any strict exact sequence of complete Tate rings
$0\to R\to R_1\oplus R_2\to R_{12}\to0$, with difference as the last map.
The [proof](../LocalPerfectoid/Questions/Q09/LaurentDescent.lean) first
lifts the sequence to restricted series by lifting null families. If a
relation is strict on both sides and on the overlap, it is strict in the
middle of the gluing problem as well. For a compatible pair of classes,
lift representatives on both sides. Divide their difference on the
overlap by the relation, lift the quotient through the difference map
and subtract multiples of the relation to glue the representatives.
Openness of the difference map and strictness of division allow small
representatives to be corrected by small elements. This proves strict
exactness after taking the algebraic quotients, so uniformity descends
and the argument repeats for the next equation.

### Globalizing the Tate proof in Lean

[LaurentTree.lean](../LocalPerfectoid/Questions/Q09/LaurentTree.lean)
refines the base cover by a finite tree. Pass to a finite rational
refinement and, in each list, include the denominator and an extra unit
of strictly smaller value than the maximum at every point. Consider the
products selecting one entry from each list, with at least one selected
entry a denominator. A maximizing product identifies a member of the
cover. Indeed choose a slot where the product uses a denominator. If
some other slot witnesses membership in the cover, change that slot to
its denominator first, then vary the original slot. Maximality shows
that no numerator in the original slot exceeds its denominator. The
product of the extra units is a lower bound. Compare the candidates
successively, starting at this unit. At every step the current maximum
is invertible on the current domain, so the next comparison is a
Laurent cut, including for valuations of arbitrary rank.

[LaurentCover.lean](../LocalPerfectoid/Questions/Q09/LaurentCover.lean)
obtains the difference surjection without noetherianity by proving an
open surjection before completion. With the stably uniform Laurent
gluing theorem this gives strict exactness. A finite projective dual
basis [transports exactness](../LocalPerfectoid/Questions/Q09/EtaleCut.lean)
through tensoring with $B$, and open mapping restores strictness. In
[GlobalSteps.lean](../LocalPerfectoid/Questions/Q09/GlobalSteps.lean)
the assertion on a domain quantifies over every complete Hausdorff
stably uniform Tate ring $D$ receiving a continuous homomorphism from
$A$ whose adic image lies there. It asks for the successive graph
equations on $D\otimes_A B$. At the leaves, inclusion of the adic
image implies the required units and power bounds. The finite étale
algebra has ordinary uniformity by the trace theorem. At an internal
node take the Laurent cut in $D$ itself. The three rational rings are
stably uniform, so binary descent applies. Taking $D=A$ proves the
global assertion.

Finally [GraphComparison.lean](../LocalPerfectoid/Questions/Q09/GraphComparison.lean)
identifies the terminal quotient by its universal property. Choose $q$
a power of the base pseudouniformizer with a power-bounded linear
expression in the numerators of the given chart. On the completed
chart this produces a bounded solution for $X$. On the graph quotient
the first equation forces $g$ to be a unit, and the other equations
give power-bounded fractions. The two maps are inverse by uniqueness
of extension. This recovers the actual completed ring with its topology.

## 4. Faithfully flat descent

For a rational localisation $A\to C$ the same datum over $B$ has ring
$B\otimes_A C$. The graph presentation commutes with taking the finite
projective summand defined by $B$, including the closure of the relations,
since the defining idempotent is continuous.
The unit $1\in B$ is unimodular as an $A$-module element. Its order ideal
is the whole ring by reduction at each maximal ideal, since every fibre
is nonzero by faithful flatness. Thus $A\to B$ has an $A$-linear
retraction. Tensoring gives a continuous linear retraction onto $C$
and hence a topological embedding of rings $C\hookrightarrow B\otimes_A C$.
Stable uniformity of $B$ now bounds $C^\circ$ inside this tensor product and
hence in $C$. No division by the rank is needed.

## 5. Incomplete and nonseparated presentations

We use stable uniformity in the sense of uniformity of every **completed**
rational ring, as in [the question](../LocalPerfectoid/Shared/NineQuestion.lean).
For an analytic Huber ring $A$, this property is equivalent to the same
property of its separated completion $R$. Indeed for data over $A$ the
completed rings agree by the universal property. Continuous maps to
complete Hausdorff rings extend uniquely to $R$, with the same conditions
of invertibility and power-boundedness on the prescribed ratios.

Here is the converse approximation, since a tuple close to generating
the unit ideal in $A$ need not generate it. Let $A_0,I$ be a pair of
definition, write $R_0$ for the closure of $A_0$ in $R$ and $J=IR_0$.
Given a datum $f_0=g,f_1,\ldots,f_m$ over $R$, choose $c_i\in R$ with
$\sum c_i f_i=1$. Choose $N$ so large that $J^N c_i\subseteq J$ for
all $i$. Approximate all $f_i$ by $f_i'\in A$ modulo $J^N$. Use
$g'=f_0'$ as denominator and **append generators of $I^N$** to the
new numerators. This is an admissible datum over $A$ since $IA=A$.

In the original chart $g^{-1}=\sum c_i(f_i/g)$, so $J^N/g$ consists
of topologically nilpotent elements. Indeed $J$ maps into the
topologically nilpotent elements and the ratios are power-bounded.
Thus $g'/g$ is one plus a topologically nilpotent, and all new ratios
are power-bounded. Conversely in the new chart over $R$, put
$u=\sum c_i f_i'\in1+J$. Since $u^{-1}\in R_0$ and
$(g')^{-1}=u^{-1}\sum c_i(f_i'/g')$, the same argument gives the
original conditions. The two maps are inverse by the universal
property. Every completed chart of $R$ therefore comes from $A$.

Finally the separated completion of $B$ in its finite-module topology
is $B\otimes_A R$, by splitting the defining finite projective idempotent
before and after completion. Finite étaleness and, when imposed, faithful
flatness persist under this base change. Applying §§1–4 to the completions
gives the theorem without any completeness or separation assumption.

For general Huber rings [Completion.lean](../LocalPerfectoid/Questions/Q09/Completion.lean)
constructs the comparison from the tensor product to the completion.
Its inverse extends the map from the original algebra into the tensor
product, which is complete since it is finite projective with the module
topology over the completed base. Density on the two factors gives the
inverse identities. Tau Ceti's stable uniformity comparison for separated
completion then applies on both sides.

## 6. Binary proof for analytic Huber rings in Lean

Here analytic means that the topologically nilpotent elements generate the unit ideal. The main issue is that no single one need be a unit. We use a common finite list throughout the proof.

### Choosing the cuts

Choose a finite family $S$ of topologically nilpotent elements generating $1$, including $0$ to handle the zero ring. At any stage write $1=cs+z$, where $s$ is a remaining generator and $z$ is in the ideal of the others. Form the ordinary Laurent cover for $f=c^2s$. On the upper chart $f$ is invertible, so $s$ is a pseudouniformizer there and on the overlap. On the lower chart $f$ is power-bounded, so $(cs)^2=fs$ is topologically nilpotent. Hence $z=1-cs$ is invertible, and we recurse with one fewer generator. This proves [analytic induction](../LocalPerfectoid/Questions/Q09/AnalyticInduction.lean). It requires no assumption about the ranks of the valuations.

Uniformity on all rational charts persists on further rational charts by the presentation-limit isomorphism. For strict Laurent gluing one uses the ordinary power-boundedness test of Buzzard and Verberkmoes. It puts the inverse image of a neighbourhood of zero in the product inside the bounded set of power-bounded elements of the base. To see why this suffices, fix an open additive subgroup $V$ of the base. The scalars $a$ with $ax$ eventually in $V$ as the two restrictions of $x$ tend to zero form an ideal. Its radical contains every topologically nilpotent element by boundedness. Thus this ideal contains one, giving the induced topology. Completeness gives a closed image. The open difference map on the uncompleted localizations has kernel the diagonal. On completion its kernel is the closure of that diagonal by the completion theorem for open additive maps. This proves [exactness](../LocalPerfectoid/Questions/Q09/AnalyticLaurent.lean).

### Simultaneous equations

Include $s^m$ for every $s$ in $S$ among the numerators on the finite étale algebra, with $m$ sufficiently large. On every Tate leaf and on every overlap, at least one of those numerators comes from an invertible element of the current base. Put this equation first in the successive graph theorem of §3, allowing the choice to vary between leaves.

To return to the fixed simultaneous list, split the chosen variable off as a coefficient disc using substitution on generators in both directions. For the first relation $a$ in that disc, multiplication by $a$ is a closed embedding. A null family in the ideal $(a)$ therefore has a unique null family of quotients. Coefficientwise reduction is an open surjection on restricted series. Its kernel is exactly the multiple of the first equation by the null-family calculation. This proves [elimination](../LocalPerfectoid/Questions/Q09/Eliminate.lean).

Closedness and the uniform quotient now follow by induction. First Koszul exactness lifts at each step as well. Reduce a relation modulo $a$, express it by an alternating matrix on the remaining indices and lift the matrix. Subtract these Koszul relations. Each remaining coefficient except the first is a multiple of $a$, and one more row and column remove all of them. Injectivity of multiplication by $a$ kills the last coefficient. This proves [the simultaneous Tate graph theorem](../LocalPerfectoid/Questions/Q09/TateGraph.lean) including in characteristic two.

### Analytic open mapping, bounded images and binary graph descent

Suppose the topologically nilpotent elements of a commutative topological
ring $A$ generate the unit ideal. Choose a finite family $s_i$ of them
generating $1$. Their powers $s_i^n$ generate $1$ for every $n$.

For a surjective linear map $u\colon M\to N$ as in
[the open mapping theorem](../LocalPerfectoid/Questions/Q09/AnalyticOpen.lean),
take a neighbourhood $U$ of zero in $M$. Choose neighbourhoods $V_i$ with
sum contained in $U$ and $W_i$ with $W_i-W_i\subseteq V_i$. For each $n$
consider the closed set of $y$ satisfying $s_i^n y\in\overline{u(W_i)}$
for every $i$. These sets cover $N$ by continuity at each lift. By Baire,
one has an interior point $y$. Write $1=\sum c_i s_i^n$. For sufficiently
small $z$, the same set contains $y+c_i z$ for every $i$. Subtract to get
$c_i s_i^n z\in\overline{u(V_i)}$. Summing gives $z\in\overline{u(U)}$.
Tau Ceti's completeness argument for first countable sources removes
the closure. This proves open mapping for a $T_0$ Baire target with only
continuous constant scalar actions. It gives strictness onto closed ranges
in a completely metrizable target.

For a continuous ring map $j\colon A\to B$, a bounded set $S\subset A$
and a neighbourhood $U$ of zero in $B$, choose $V_i$ with sum in $U$
and $W_i,Y_i$ with $W_i Y_i\subseteq V_i$. Take $n$ large enough that
$j(s_i^n S)\subseteq Y_i$ simultaneously. For $1=\sum c_i s_i^n$ and
$t$ sufficiently small we have $t j(c_i)\in W_i$, so $t j(S)\subseteq U$.
Hence $j$ preserves bounded sets even without any Huber structure on $B$.
Uniformity pulls back along a ring map inducing the source topology.

For an exact binary cut $A\to B\times C\to D$, give all four rings compatible families
of equations a,b,c,d. Suppose the ideal generated by d has its specified
first syzygies generated by the alternating Koszul relations. If a global
element belongs to the ideal on both sides, the differences of coefficient
vectors on the overlap form such a syzygy. Write this vector as $(w-w^{\mathsf t})d$
and lift w entrywise through $B\times C\to D$. Subtract the corresponding Koszul
relations on both sides. The corrected coefficients glue, proving
membership in the global ideal. This proves separation and closedness
of the global ideal if the two side ideals are closed. The quotient cut
is exact by lifting the coefficients of a difference on the overlap.
When all three local ideals are closed, analytic open mapping gives
strictness of the quotient cut.

The Lean proof applies this to the simultaneous ideal $(gX_i-f_i)$ in
restricted series. Exactness before quotienting follows from
`StrictCut.series_cut`. In `Analytic.graph_good.descend`, closed ideals
and uniform quotients on the two sides, and a closed ideal with vanishing
first Koszul homology on the overlap, imply a closed ideal and uniform
quotient on the base.

The finite étale algebra is carried through the cuts by tensoring over the original base. Finite projectivity gives exactness and open mapping restores strictness. The overlap always has an invertible base numerator, so the Tate graph theorem supplies first Koszul exactness exactly where needed. Induction descends closedness and uniformity to the simultaneous graph on the original algebra.

### Comparison with the completed chart

Let A be complete analytic and T a finite set spanning an open ideal. For
each topologically nilpotent x some power lies in that ideal. The unit
ideal condition on the topologically nilpotent elements gives a finite
family generating the unit ideal, and its common powers again generate
the unit ideal. Thus T spans 1.

Write 1 as a linear combination of T. For any sufficiently small y,
multiplying those coefficients by y makes them power-bounded, as the
power-bounded subring is open. Hence every sufficiently small y is a
power-bounded combination of T. This permits adjoining arbitrarily many
specified sufficiently small numerators, including sufficiently high
powers of any finite list of topologically nilpotent elements taken from
an analytic base. The denominator g can also be used in the combinations.

For such a list f containing T, assume that the ideal generated by
$g X_i-f_i$ in the restricted power series ring is closed. Its quotient
Q is complete Hausdorff. In Q, g is a unit because it divides every member
of T. Each t/g is a power-bounded variable class for t in T. Therefore
the universal property of the completed localization L supplies $L\to Q$.
Conversely each $f_i/g$ is power-bounded in L by its specified expression,
using preservation of boundedness under continuous maps from an analytic
base. Substitution gives $Q\to L$. These continuous homomorphisms are
inverse by uniqueness for L and, on Q, by agreement on constants and
cancellation of g to check the variables. In particular uniformity of
the algebraic quotient implies uniformity of L.

The Lean theorem graph_comparison provides the continuous ring equivalence
including compatibility on constants. The theorem uniform_charts_of_graph_map
implements the reduction with simultaneous powers of a prescribed family
from the base. It imposes neither a Tate condition nor a global choice
of one topologically nilpotent unit.

### Descent for arbitrary Huber pairs and completion of analytic ascent

Fix pairs of definition in two Huber rings A and D and a continuous adic
homomorphism e from A to D. Suppose there is a continuous A-linear map r
from D to A with r(1) = 1. A rational datum (T, s) in A gives an open ideal
after applying e, by adicity. The localized ring map j from A[1/s] to
D[1/e(s)] is again adic, by composing with the two localization maps.
Localizing r gives an additive retraction l of j. To see continuity, fix
m and choose n with r carrying the nth ideal of definition into the mth.
A generator in the nth localized ideal is a product of a coefficient from
that ideal with a word in e(t)/e(s) for t in T. Applying l replaces its
coefficient by the image under r and replaces each ratio by t/s. The
localized retraction is therefore continuous. Hence j induces the topology
of its source. A bounded subset of its target pulls back to a bounded
subset of its source, and adicity implies that powerbounded elements map
to powerbounded elements. Uniformity thus descends on each chart, before
and after separated completion.

For finite module algebras the structure map is adic because the submodule
generated by an open ideal is open. For finite projective faithfully flat
algebras the ideal of all evaluations of linear forms at 1 is the whole
ring, giving such a linear retraction. This proves descent for finite étale
faithfully flat morphisms of arbitrary Huber pairs, with no analyticity,
Tate, completeness or separation assumption.

The algebraic base change of a finite étale algebra to a completed
topological ring is a finite projective summand of a finite free module
and is already complete Hausdorff in the module topology. The comparison
with the completion of the algebra is an isomorphism by the universal
property. The proof of completed_finite_etale thus works for topological
rings in arbitrary universes. Since topologically nilpotent elements
generating the unit ideal continue to do so under a continuous map, and
rational sections are unchanged by completion, the analytic ascent
statement for arbitrary pairs is equivalent to the complete Hausdorff
case on the underlying finite étale algebras. The reverse implication
uses the pair with plus ring $A^\circ$ and the finite algebra pair.
