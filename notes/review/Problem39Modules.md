# Problem 39. A test with finite modules over a ring of definition

See the [Lean-checked intrinsic unit test](../Problem39Intrinsic.md) for strict affinoids, including nonreduced rings. The [companion note](Problem39.md) gives an earlier approach.

## Statement

Let $K$ be a complete nontrivially valued nonarchimedean field and $A$ a $K$-affinoid algebra, in the usual Tate sense, a quotient of a finite-variable Tate algebra. Write $j$ for the upper degree in [Kedlaya's question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_39). The cohomology is on the adic space with its ordinary topology. Section 8 treats arbitrary affinoid radii.

Here is a proposed answer in both characteristics. It has a uniform quantifier over finitely generated ideals. **For each ideal one auxiliary ideal works simultaneously for all the classes and all the requested degrees.** With a finite-type presentation of the affinoid, the test for a proposed pair of ideals involves only finitely presented modules and finite systems of linear equations. There is also a presentation-free version using only the underlying abstract ring. The criterion is not a decision algorithm, and it does not assume resolution of singularities, smoothness, normality, seminormality, or an assertion about the cohomology of normal affinoids. [Section 5A](#5a-a-test-at-denominator-one) gives a denominator-one variant. Its equivalence to the cohomological bound on the spectrum of a Tate affinoid for every plus-ring is proved in Lean via a single thickening and transfer between models. The stronger integral comparison is a mathematical argument for review.

Pass to $B=A_{\mathrm{red}}$. Choose any surjection
$$
 K\langle X_1,\ldots,X_s\rangle\twoheadrightarrow B,\qquad
 R=\operatorname{im}\big(K^\circ\langle X_1,\ldots,X_s\rangle\longrightarrow B\big).
$$
Fix $0<|\pi|<1$ in $K$. Call a finite nonempty list $f=(f_1,\ldots,f_d)$ in $R$ admissible if its ideal $I$ contains some power of $\pi$, or equivalently $IB=B$.

Form the ordinary graded Rees ring $S_f=\bigoplus_{n\ge0}I^nt^n$ and its graded presentation by $P=R[Y_1,\ldots,Y_d]$, with $Y_i\mapsto f_i t$. Take the first $d+2$ free terms of any graded resolution of $S_f$ by finite direct sums of $P(-a)$, with $a\ge0$. This is possible by Section 2. Choose $M_f\ge1$ at least the largest shift $a$ in these terms.

For an integer $m\ge1$, form the following finite complex in degrees $0,\ldots,d$.
$$
 C_m^k(f)=\bigoplus_{i_1<\cdots<i_k} I^{km},\quad
 (\partial c)_{i_1\ldots i_{k+1}}
 =\sum_{\nu=1}^{k+1}(-1)^{\nu-1}f_{i_\nu}^m
    c_{i_1\ldots\widehat{i_\nu}\ldots i_{k+1}} .
$$
In particular $C_m^0=R$. Extend the arrays by alternation, setting entries with repetitions to zero also in characteristic two.

For another admissible list $h=(h_a)$, let $fh$ mean the list of all products $f_i h_a$. For $r\ge m$ there is a cochain map
$$
 P_{m,r}:C_m^\bullet(f)\longrightarrow C_r^\bullet(fh),\qquad
 (P_{m,r}c)_{(i_1,a_1),\ldots,(i_k,a_k)}
  =\left(\prod_{\nu=1}^k f_{i_\nu}^{\,r-m}h_{a_\nu}^{\,r}\right)c_{i_1\ldots i_k}.
$$
Indeed the numerator lies in $(IJ)^{kr}$ for $J=(h_a)$, and the formula commutes with $\partial$, including the cases with repeated first indices.

**Finite-module criterion.** Require
$$
 \boxed{\quad \exists N\ge1\ \ \forall f\ \ \exists h\ \
    \pi^N P_{m,r}(\ker\partial_f^k)\ \subset\
    \operatorname{im}\partial_{fh}^{k-1}
    \quad(2\le k\le j+1),\quad} \tag{1}
$$
where $f,h$ range over admissible lists, $m=M_f$ and $r=\max(M_f,M_{fh})$. For each $f,h$ all kernels in (1) are finitely generated. Thus it suffices to solve the displayed boundary equations for generators. All allowed choices of the resolutions and sufficiently large bounds give the same answer.

**Theorem.** Condition (1) holds exactly when, for one or equivalently every plus-ring $A^+$, the groups
$$
  H^i(\operatorname{Spa}(A,A^+),\mathcal O^+),\qquad 1\le i\le j,
$$
are each annihilated by some topologically nilpotent unit. A common exponent of $\pi$ can be used. Section 6 gives an equivalent criterion in the abstract ring alone. The direct argument for this last assertion in Section 7 applies even to isomorphisms which do not preserve the coefficient field.

## 1. Reduction and changes of plus-ring

A plus-ring contains all topologically nilpotent elements, because it is open and integrally closed. In particular if $u$ is a topologically nilpotent unit, $\pi^n/u$ belongs to it for large $n$. The bounds in the question may therefore be replaced by a fixed power of $\pi$, taking a maximum for the finitely many degrees.

Every valuation kills the nilradical. The map to the reduction gives a homeomorphism preserving rational domains. The image plus-ring is open and integrally closed since a monic relation modulo the nilradical lifts to one after taking a power. Rational localization of an affinoid quotient commutes with the quotient. The kernel of $\mathcal O_X^+\to\mathcal O_{X_{\mathrm{red}}}^+$ is the coherent ideal sheaf arising from the nilradical of $A$, and surjectivity on rational domains follows because all lifts have the same pointwise values. Tate acyclicity for coherent sheaves gives the same positive integral cohomology. We may henceforth use reduced $B$.

Write $X=\operatorname{Spa}(B,B^+)$, $Y=\operatorname{Spa}(B,B^\circ)$, and let $u:Y\hookrightarrow X$ be the inclusion. Here is one direct proof of the required independence, also explaining why the extra higher-rank points cause no difficulty.

For $x\in X$ let $\Delta$ be the convex subgroup of its multiplicative value group generated by the values $|a(x)|>1$ with $a\in B^\circ$. Every element of this subgroup is smaller than $|\pi(x)|^{-1}$. Indeed each is bounded above by a finite product of those generators, hence by $|b(x)|$ for $b\in B^\circ$, and $\pi b$ is topologically nilpotent. Coarsening by $\Delta$ defines a point $v(x)$ of $Y$. The coarsening is continuous as a valuation since the powers of $\pi$ are still cofinal towards zero, the given open ring of definition is bounded by one, and $\pi$ still has value strictly less than one. This point is a generization of $x$.

The sets $U\cap Y$, for $U$ an open neighborhood of $x$, are cofinal among neighborhoods of $v(x)$ in $Y$. In fact if a rational neighborhood is given by $|t_i|\le |s|\ne0$, the inequalities at $v(x)$ imply $|t_i(x)|\le|a(x)s(x)|$ simultaneously for some $a\in B^\circ$ of nonzero value at $x$. This follows by multiplying finitely many generators for upper bounds in $\Delta$. The inequalities $|t_i|\le |as|$ and $|\pi^l|\le |as|$ for sufficiently large $l$ define a rational neighborhood of $x$ whose intersection with $Y$ is in the given neighborhood. Consequently $(u_*F)_x=F_{v(x)}$ for every abelian sheaf $F$ on $Y$. Thus $u_*$ is exact and, as a right adjoint to an exact functor, preserves injectives.

On every rational $U$ of $X$, the same rational localization of $B$ computes analytic sections on $U$ and on $U\cap Y$. Inside this common ring,
$$
   \pi\mathcal O_Y^+(U\cap Y)\subseteq\mathcal O_X^+(U)
            \subseteq\mathcal O_Y^+(U\cap Y).
$$
For the first inclusion evaluate at $v(x)$ for each $x\in U$. If the value of a section at $x$ exceeds one but its coarsening is at most one, the value belongs to $\Delta$, and multiplying by $\pi$ brings it below one. This use of coarsening on rational sections follows also by approximating in the localization by algebraic fractions with error of value at most $|\pi|$ at both points. The two sheaf maps, restriction and multiplication by $\pi$, have composites $\pi$. It follows that the two cohomology bounds differ by at most one power of $\pi$.

## 2. Finite generation and a bound for the exponent in the complex

The finite presentation assertion here uses an actual affinoid presentation. We will use the following standard facts for an algebra $D$ topologically of finite type over $K^\circ$. Every finite $D$-module is $\pi$-adically complete and separated, and a finite $D$-module which is $K^\circ$-torsion-free is finitely presented. See [Zavyalov, Lemma 3.1.6(1),(3)](https://bogdanzavyalov.com/refs/papers/Quotients.pdf#page=13) and the references there to Bosch and Raynaud–Gruson. Over a rank-one valuation ring torsion-freeness here is equivalent to $\pi$-torsion-freeness, since each nonzero element divides a power of $\pi$.

The image $R$ in the statement is a bounded open subring of $B$ by the quotient topology and is topologically of finite type and torsion-free over $K^\circ$. In particular $R$ is coherent, because every finitely generated ideal is torsion-free and thus finitely presented. Also $\pi\in\operatorname{Jac}(R)$ by the geometric series.

Let $M$ be any finitely generated nonnegatively graded $P$-module with no $\pi$-torsion. Take a finite graded free surjection $F\to M$ with kernel $L$. Each $M_a$ is finite and $\pi$-torsion-free over $R$, hence finitely presented, so $L_a$ is finite. Moreover
$$
       0\longrightarrow L/\pi L\longrightarrow F/\pi F\longrightarrow M/\pi M
          \longrightarrow 0
$$
is exact. The $\pi$-adic completion $\widehat M$ is a finite $\widehat P=R\langle Y_1,\ldots,Y_d\rangle$-module. Indeed a finite set of module generators lifts compatible residues by successive approximation, adding multiples of $\pi^n$ to the coefficients at the $n$-th step. Regularity of $\pi$ on $M$ implies that $\widehat M$ is $\pi$-torsion-free and $\widehat M/\pi\widehat M=M/\pi M$. For the first claim, if $\pi x=0$, each residue of $x$ modulo $\pi^{n+1}$ vanishes modulo $\pi^n$. For the second, elements zero modulo $\pi$ can be divided compatibly by $\pi$, reading level $n+1$ to get level $n$.

By the same finite presentation theorem over $\widehat P$, $\widehat M$ is finitely presented. Reducing a presentation modulo $\pi$ proves that $M/\pi M$ is finitely presented over $P/\pi P$. Hence $L/\pi L$ is finitely generated. Choose a finite list of homogeneous lifts of generators in $L$. Degree by degree they generate $L$ by Nakayama's lemma applied to the finite $R$-modules $L_a$. Now $L$ is itself $\pi$-torsion-free, so we can repeat this argument. Starting with $M=S_f\subset R[t]$ proves the resolution assertion.

For such a graded module define $C_m^k(M)$ as the direct sum, over $k$-element sets, of $M_{km}$, with differential given by multiplication by $Y_i^m$ and the alternating signs above. For $m'\ge m$, multiply a component indexed by $E$ by $\prod_{i\in E} Y_i^{m'-m}$. These transition maps are functorial and commute with the differentials. For $M=S_f$ this is the complex in (1).

For $P(-a)$, the complex is a graded part of the cochain Koszul complex of $Y_1^m,\ldots,Y_d^m$. Since these form a regular sequence, the sole possible cohomology is in degree $d$, where it is the degree $dm-a$ part of $P/(Y_1^m,\ldots,Y_d^m)$. Its monomials $Y^e$ have $e_i<m$ and $\sum_i(m-e_i)=a$. For $m\ge a$ the index set of positive deficits is independent of $m$, and the transition maps identify the bases. Hence every cohomology group of a free term stabilizes by the claimed bound.

Pass to $M$ by the exact sequences of graded syzygies
$0\to M_{s+1}\to F_s\to M_s\to0$ with $M_0=M$. The complexes are exact functors of the graded module. The group $H^d(C_m(M_s))$ is the cokernel of the corresponding map for $F_{s+1}\to F_s$, since the complexes stop in degree $d$. In degree $d-1$ one takes the kernel of the map in degree $d$ from $M_{s+1}$ to $F_s$. Lower degrees follow by shifting from $M_s$ to $M_{s+1}$. This proves stabilization by the bound from the first $d+2$ terms in every degree. The cohomology modules are finitely presented over $R$ since each term is and $R$ is coherent. In particular the kernels of the tests in (1) are finite $R$-modules.

## 3. The algebraic meaning of the complexes

For this section and the next, $R$ can be **any bounded open subring** of $B$ containing $\pi$. In particular $B=R[1/\pi]$, and $\pi$ acts regularly on $R$. We use
$$
    W_I=\operatorname{Proj} S_f=\operatorname{Bl}_I\operatorname{Spec} R.
$$
For $i\ge1$,
$$
   H^i(W_I,\mathcal O_{W_I})=
       \varinjlim_m H^{i+1}(C_m^\bullet(f)). \tag{2}
$$
Indeed the standard affine chart for $f_i t$ has ring $R[I/f_i]\subset R[1/f_i]$. The intersection of $k$ specified charts is the degree-zero localization for the product of the $k$ elements $f_i t$. A section there is represented by a numerator in $I^{km}$ over the $m$-th power of the product of the $k$ corresponding $f_i$. Equality is witnessed by increasing that exponent, which deals also with zero divisors. Thus the filtered limit of the finite complexes is the augmented Čech complex on that affine cover. It computes the indicated groups because the scheme is separated and all these intersections are affine. The identification is also the degree-zero Čech local cohomology of the Rees algebra with respect to its irrelevant ideal. No comparison between Čech and derived local cohomology over a nonnoetherian ring is needed.

For a refinement $f\leadsto fh$, the chart for $f_i h_a$ maps to that for $f_i$, using $f_l/f_i=(f_l h_a)/(f_i h_a)$. These maps glue and compose since they agree on the schematically dense open $D(\pi)$ and the targets are separated. Schematic density follows from regularity of $\pi$ on all chart rings. Pullback is precisely the cochain map $P_{m,r}$ after clearing denominators. One can index the directed system by finite multisets of admissible lists, ordered by inclusion, using their product at each stage. This avoids choices concerning divisibility of ideals. Refining a given stage by any other list is always allowed.

## 4. Exact comparison in every degree

**Center maps in Lean.** [Center.lean](../../LocalPerfectoid/Questions/Q39/Center.lean)
works with an open subring $R$ of a topological ring $B$ containing a
pseudouniformizer $\pi$ of $B$. On the locus where $d\in I$ has maximal
nonzero value, the valuation extends to $R[1/d]$ and is at most one on
$R[I/d]$. Its center is the ideal of elements of value less than one.
For $a/d^n$ the inverse image of the basic open is the additional
inequality $|d|^n\le |a|$. These maps are continuous and commute with
face maps and product projections. Tuple domains are exactly the finite
intersections. All rational domains with open numerator ideal arise
from admissible lists.

For surjectivity onto the special fibre, $\pi$ stays regular under
localization and passage to the chart subring. Given a prime over $\pi$,
choose a minimal prime below it and a valuation with that support and
the prescribed center. Then $0<|\pi|<1$. Extend from $R$ to $B=R[1/\pi]$
and take the continuous horizontal specialization. The comparison with
the power of $\pi$ in $I$ keeps $d$ away from zero, so strict inequalities
against $d^n$ are preserved. This recovers the specified center, including
for higher-rank valuations. [Limit.lean](../../LocalPerfectoid/Questions/Q39/Limit.lean)
proves (4) in affine coordinates. A point specifies one prime over $\pi$
on each chart that contains it, with change-of-chart and product
compatibility. On a fixed ideal, the overlap is the principal localization
for the ratio of denominators. The preimages of prescribed centers are
closed for the constructible topology. Product charts and surjectivity give
the finite intersection property. Compactness then supplies a point giving
all prescribed centers. The change-of-chart condition rules out extra
centers. Rational opens give uniqueness and continuity of the inverse.
Moreover finitely many quasi-compact opens descend simultaneously to a
single stage. Every open cover admits a refinement by a full product
with a prescribed admissible list.

Let $R^+$ be the integral closure of $R$ in $B$. This is a plus-ring, since a monic integral equation over a bounded subring bounds all powers. Write $X_R=\operatorname{Spa}(B,R^+)$. We prove
$$
   \boxed{\quad
     \varinjlim_I H^i(W_I,\mathcal O_{W_I})
        \ \xrightarrow{\ \sim\ }\ H^i(X_R,\mathcal O^+)
       \quad(i\ge0).\quad} \tag{3}
$$
The point of (3) is that it uses ordinary algebraic blowups, without completions, normalizations or formal models on the left. It is useful to justify the comparison directly for the possibly nonnoetherian $R$. There is a second, shorter proof for $i>0$ using the quotient by integral sections in the companion note.

### Centers and the topology

Set $Z_I=V(\pi)\subset W_I$. There is a homeomorphism of spectral spaces
$$
                        X_R\simeq\varprojlim_I Z_I . \tag{4}
$$
Indeed the condition on a continuous valuation is just that it be bounded by one on $R$. For each $I$, choose a generator $f_i$ of maximum value. Its value is nonzero because $\pi^l\in I$ for some $l$. On the chart $R[I/f_i]$ every element has value at most one. Those of value less than one give the center. The charts agree on overlaps and the centers are compatible. The inverse image of this chart is exactly the rational domain $|f_l|\le |f_i|\ne0$ for all $l$. The inverse image of the principal open for a chart fraction $a/f_i^e$ is the further condition $|a|=|f_i|^e$. It is quasi-compact open since $|f_i|$ is bounded below by a power of $|\pi|$ there. All rational domains occur as chart inverse images by clearing scalar denominators. This proves topological embedding, including injectivity by the $T_0$ property. The special fibre transition maps are spectral since they are quasi-compact morphisms between quasi-compact separated schemes.

To see surjectivity take a compatible family of centers $z_I$, and put $L=\varinjlim_I\mathcal O_{W_I,z_I}$. It is local with $\pi$ a nonunit nonzerodivisor. Choose a prime avoiding $\pi$ by localizing, quotient by it, and dominate the resulting local domain by a valuation ring $V$ of its fraction field. In $V$ the ideal $P=\bigcap_{n\ge1}\pi^n V$ is prime. Indeed each element outside it divides some power of $\pi$, and so does any product of two such elements, whereas no element in $P$ does. Thus $V/P$ is a valuation ring with $\pi\ne0$ and its powers cofinal towards zero. The map from $R$ to this ring determines a continuous valuation of $B=R[1/\pi]$, since $R$ is open bounded and $\pi^n R$ is a basis at zero. It has the required centers. The chosen local ring maps are local, and a chart denominator $f_i$ divides a power of $\pi$ in the corresponding chart so it is never killed. The same construction starting at a single local ring $\mathcal O_{W_I,z}$ shows that every $z\in Z_I$ occurs as a center.

[Fibre.lean](../../LocalPerfectoid/Questions/Q39/Fibre.lean) constructs
each individual $Z_I$ from its chart coordinates with the principal-open
topology. The thickened affine charts have open embeddings, all the
projections and transition maps are spectral surjections, and the cone
is a limit in the category of topological spaces. For a compact open $U$
of the limit, [Opens.lean](../../LocalPerfectoid/Questions/Q39/Opens.lean)
uses the largest open of a stage with preimage contained in $U$ once
$U$ descends. Before that it takes the whole stage. This choice yields
contravariant transition maps at all indices and respects finite unions
and intersections eventually.

### Sheaves modulo powers of $\pi$

The center maps $p_I:X_R\to W_I$ carry regular functions to integral analytic functions. This is immediate on the chart rings, and localizing a chart at a principal open just inverts an element of value one on its inverse image. Its inverse is analytic there by rational localization. For each $n\ge1$ the compatible sheaf maps give
$$
   \varinjlim_I p_I^{-1}(\mathcal O_{W_I}/\pi^n)
                \ \simeq\ \mathcal O^+/\pi^n . \tag{5}
$$
Here quotients are sheaf quotients. We check (5) on stalks.

[Stalk.lean](../../LocalPerfectoid/Questions/Q39/Stalk.lean) proves the
two elementwise assertions below for the actual stalk of the integral
presheaf, using the localizations at the chart centers. In particular,
a list of length three suffices to represent a class, and a single product
with a list of length three detects a zero class. [StalkLimit.lean](../../LocalPerfectoid/Questions/Q39/StalkLimit.lean)
expresses this as the universal property of the filtered colimit both in
commutative rings and in abelian groups. The index preorder consists of
charts through the point, ordered by product refinement. The transition
maps on localized rings are independent of the choice of factorization,
since the original denominator remains regular on the product chart.
These are local statements.
Assembling them into a comparison on cohomology requires additional work.

An element of $L$ at a given point $x$ has the form $a/b$ with $a,b\in R$ and $b$ dividing a power of $\pi$ in $L$. Indeed one can put the numerator and denominator of a chart local fraction over the same power of $f_i$, and the chart denominator fraction is a local unit. In particular $b$ is regular in $L$ and nonzero at $x$. If the analytic germ vanishes modulo $\pi^n$, then $|a(x)|\le|\pi^n b(x)|$. Refine by the list
$(\pi^n b,a,\pi^l)$ with $l$ large enough that $|\pi^l(x)|\le|\pi^n b(x)|$. The center lies in the first chart, so $a/(\pi^n b)\in L$. This proves injectivity.

Conversely a germ on the right lifts to an integral analytic function on some chart domain. On such a domain the algebraic fractions $B[1/f_i]$ are dense in the analytic ring by the construction of rational localization with ring of definition $R[I/f_i]$ before completion. The closure of this ring of definition consists of integral sections. Hence an approximation can be made with error in $\pi^n\mathcal O^+$. The approximant $a/b$, a fraction in $B[1/f_i]$ written with $a,b\in R$ and $b=\pi^e f_i^s$, has value at most one at $x$. The same refinement by $(b,a,\pi^l)$ puts this fraction in $L$. This proves surjectivity.

[Quotient.lean](../../LocalPerfectoid/Questions/Q39/Quotient.lean)
identifies the stalk of the cokernel in abelian sheaves with the
corresponding filtered colimit. For the continuity step,
[Continuity.lean](../../LocalPerfectoid/Questions/Q39/Continuity.lean)
uses Mayer–Vietoris on compact opens. To prove injectivity in a given
degree, first treat kernel elements vanishing on both halves. Their
primitives on the intersection can be adjusted by classes on the two
halves using bijectivity in the preceding degree. Then glue local lifts
using injectivity on the intersection and correct the discrepancy by a
connecting image. [Directed.lean](../../LocalPerfectoid/Questions/Q39/Directed.lean)
needs only eventual exactness for each pair of opens. The functorial
pullbacks in [Inverse.lean](../../LocalPerfectoid/Questions/Q39/Inverse.lean)
respect the connecting maps. Matching the resulting cohomology with the
algebraic chart complex is a separate task.

[LimitCohomology.lean](../../LocalPerfectoid/Questions/Q39/LimitCohomology.lean)
proves continuity for surjective projections with eventual descent of compact opens.
Given compatible maps of abelian sheaves, it suffices that every germ lifts
from some stage and a germ mapping to zero dies on a refinement.
[LocalStages.lean](../../LocalPerfectoid/Questions/Q39/LocalStages.lean)
shrinks to a compact neighbourhood and descends that neighbourhood
to turn both germ conditions into local statements about sections.
Higher classes vanish locally already on their stage of definition.
[Descent.lean](../../LocalPerfectoid/Questions/Q39/Descent.lean)
verifies Mayer–Vietoris exactness once the opens descend. The maps
in the conclusion are pullback and change of coefficients.
[ExactStages.lean](../../LocalPerfectoid/Questions/Q39/ExactStages.lean)
proves compatibility with the connecting maps for multiplication
by a regular scalar and the integral transfer theorem for these maps.

By [Stacks Project, Lemma 20.19.3](https://stacks.math.columbia.edu/tag/01FE), cohomology commutes with systems of abelian sheaves on such a cofiltered inverse limit of spectral spaces. Apply it to (5) on the $Z_I$. The quotient sheaves on the $W_I$ are supported on $Z_I$, and closed direct image is exact and preserves injectives. Therefore for every $q\ge0$ and $n\ge1$
$$
    \varinjlim_I H^q(W_I,\mathcal O_{W_I}/\pi^n)
       \simeq H^q(X_R,\mathcal O^+/\pi^n). \tag{6}
$$

**Special-fibre form of (6) in Lean.**
[ModelSheaf.lean](../../LocalPerfectoid/Questions/Q39/ModelSheaf.lean)
defines the sheaf on $Z_I$ directly. At each point choose an active
chart and take its local ring modulo $\pi^n$. Sections are functions
with these values locally represented by a fraction on an active
chart, with denominator outside the center. The stalk is the specified
quotient. On an overlap the two evaluations agree by regularity of
the chart denominators before reduction.
[Transition.lean](../../LocalPerfectoid/Questions/Q39/Transition.lean)
constructs the transition maps by evaluating the fractions on the
product charts and checks the composition law.

[ChartSection.lean](../../LocalPerfectoid/Questions/Q39/ChartSection.lean)
spreads a representative of an integral germ to a local section by
clearing denominators and shrinking until the cleared identity holds.
Cancellation is in the analytic stalk. [AnalyticMap.lean](../../LocalPerfectoid/Questions/Q39/AnalyticMap.lean)
then glues the evaluation maps on stalks to give a morphism of sheaves.
[Detect.lean](../../LocalPerfectoid/Questions/Q39/Detect.lean)
verifies both germ conditions by products with three-generator ideals.
[Modulo.lean](../../LocalPerfectoid/Questions/Q39/Modulo.lean) proves
the direct-limit isomorphism with the local fraction sheaves on $Z_I$
on the left, for a complete Hausdorff Tate ring with sheafy rational
sections, an open subring of power-bounded elements containing the chosen
ring of definition and a pseudouniformizer in that subring. The proof
works for all degrees and all powers.

### Passing to integral sections without an inverse-limit assumption

**Degree zero in Lean.** [GlobalFunctions.lean](../../LocalPerfectoid/Questions/Q39/GlobalFunctions.lean)
starts from closed arrays in arity one without dividing out the constants.
Write a common representative as $x_i/f_i^m$. After increasing $m$ the
cocycle condition holds on numerators. Choose $\pi^N=\sum c_i f_i^m$.
Then $b=\pi^{-N}\sum c_i x_i$ satisfies $x_i=f_i^m b$ for all $i$.
Raising denominators and comparing the numerators proves uniqueness in
both directions even with zero divisors. The center inequalities imply
integrality of $b$ by the valuative criterion.

Conversely choose a finite generating family for the $R$-module $R[b]$
and include $1$. Multiply every generator by the same $\pi^N$ so it lies
in $R$. The resulting list $f$ generates an admissible ideal stable under
multiplication by $b$. Thus $x_i=f_i b$ belongs to that ideal and gives
a degree-zero cocycle already at exponent one.
[GlobalSections.lean](../../LocalPerfectoid/Questions/Q39/GlobalSections.lean)
uses the global-section isomorphism and the stalk valuations to prove
that the injective maps from the chart groups to the global sections
of the integral presheaf are compatible and jointly surjective for
complete separated $B$.
[DegreeZero.lean](../../LocalPerfectoid/Questions/Q39/DegreeZero.lean)
checks linearity and the same comparison properties with target the
ordinary sheaf cohomology group $H^0(X_R,\mathcal O^+)$ when the
analytic presheaf is a sheaf.

In degree zero (3) is injective by schematic density of $D(\pi)=\operatorname{Spec}B$ and Tate's theorem on global functions. Indeed the pullback of a regular section equals its generic function in $B$, as can be checked as an equality of fractions on each chart. For surjectivity let $a/\pi^m\in B$, with $a\in R$, be integral on $X_R$. In the blowup of $(a,\pi^m)$ the $\pi^m$-chart contains every special point by surjectivity of the center map and the integral bound. It also contains the generic open. Thus this chart is the whole blowup, and $a/\pi^m$ is a regular section.

In every positive degree both sides of (3) are elementwise $\pi$-power torsion. On the left localize the finite affine Čech complex at $\pi$, yielding cohomology of the affine generic open. On the right $\mathcal O^+[1/\pi]=\mathcal O$, and cohomology on the spectral space commutes with filtered colimits by [Stacks Project, Lemma 20.19.1](https://stacks.math.columbia.edu/tag/01FE). Apply Tate acyclicity.

**Elementwise torsion in Lean.** The proof in
[Torsion.lean](../../LocalPerfectoid/Questions/Q39/Torsion.lean)
applies more generally to complete separated Tate rings with sheafy
rational sections, an open subring of power-bounded elements and a
compatible pair of definition. It includes the strongly noetherian case.
It does not require higher Tate acyclicity.

A positive-degree cohomology class vanishes locally. In the Ext
description, pull back along an epimorphism effacing the class, then
lift the free generator locally. Refine this cover by the binary Laurent
tree from Problem 9. Induct on the degree and then up the tree. If the
restrictions to both halves are torsion, multiply by one power of $\pi$
to kill both. By Mayer–Vietoris the result comes from a class one degree
lower on the intersection. In degrees above one the outer induction
applies immediately. For degree one, split an ordinary section on the
intersection as a difference of restrictions. On either half the
integral subring is open in the completed rational ring, so both lifts
become integral after multiplication by a sufficiently large common
power of $\pi$. This kills the connecting image. The argument gives
elementwise torsion with no bound independent of the class.

Write $M^q,N^q$ for the two sides of (3). Multiplication by $\pi^n$ is injective on both kinds of sheaves. Its long exact sequences, filtered on the algebraic side, put the degree $q$ groups in (6) between $M^q/\pi^n$ and $M^{q+1}[\pi^n]$, and respectively between $N^q/\pi^n$ and $N^{q+1}[\pi^n]$, in natural short exact sequences. Starting from $M^0\simeq N^0$, (6) identifies the $\pi^n$-torsion in the next degree for all $n$. Since these subgroups exhaust that degree, induction proves (3). In particular no passage of cohomology through a $\pi$-adic inverse limit has been assumed.

**One reduction suffices.** [Transfer.lean](../../LocalPerfectoid/Questions/Q39/Transfer.lean)
gives a shorter integral argument. Insertion at $i$ contracts multiplication
by $f_i^m$ at level $m$. If $\pi^n\in I$, the same exponent
$n\max(m,(m-1)\# f+1)$ annihilates every positive degree at this level.
For integral surjectivity in degree $q>0$, induct on the exponent killing
a given target class $y$. Lift $\pi y$ to $x$. Since its reduction is
zero on the target, injectivity of (6) for $n=1$ gives $x=\pi z$.
The difference between $y$ and the image of $z$ is killed by $\pi$.
Lift it via the preceding connecting map using surjectivity of (6) in
degree $q-1$. For injectivity, induction on the order of a kernel element
reduces to a class killed by $\pi$. Write it as a connecting image. The
corresponding element modulo $\pi$ on the target lifts integrally, hence
lifts from the source by surjectivity in degree $q-1$. Injectivity of the
modulo $\pi$ comparison then gives vanishing.
[Pullback.lean](../../LocalPerfectoid/Questions/Q39/Pullback.lean) checks
compatibility with the connecting maps for a change of site. These
results require (6) only for $n=1$ and $0\le q\le j$. For the annihilator criterion the following direct proof bypasses the integral comparison.

**Testing a given exponent directly.** For a complete separated
Tate ring with sheafy rational sections as above,
[Bockstein.lean](../../LocalPerfectoid/Questions/Q39/Bockstein.lean)
proves the equivalence
$$
 \pi^N H^{q+1}(X_R,\mathcal O^+)=0
 \quad\Longleftrightarrow\quad
 \operatorname{im}\big(H^q(\mathcal O^+/\pi^{N+1})\to H^q(\mathcal O^+/\pi)\big)
 \subseteq
 \operatorname{im}\big(H^q(\mathcal O^+)\to H^q(\mathcal O^+/\pi)\big).
$$
Indeed applying the connecting map modulo $\pi$ to the left image gives
precisely $\pi^N H^{q+1}(\mathcal O^+)[\pi^{N+1}]$, by naturality.
If this vanishes and the group is elementwise torsion, induction on the
order of each element proves the claimed bound. For $q=0$ the integral
lifts on the right may all be sought among denominator-one chart cycles.
The left image still involves a sheaf quotient.

### A criterion using a single thickening

[PairTest.lean](../../LocalPerfectoid/Questions/Q39/PairTest.lean)
gives a different answer applicable to a complete Hausdorff strongly
noetherian Tate pair $(B,R)$, where $R$ **is** the plus-ring. Choose any
pseudouniformizer $\pi$ in $R$. For $j\ge0$ consider the following test
for an integer $N\ge0$.

* Use every finitely generated ideal $I$ containing a power of $\pi$.
  Use the sheaf of local fractions modulo $\pi^{N+1}$ on $Z_I$ as above.
* Multiply a class in any degree $0\le q\le j$ by $\pi^N$. In degree
  zero allow subtraction of a constant $r\in R$.
* The resulting class must vanish after pullback to $Z_{IJ}$ for
  some finitely generated $J$ containing a power of $\pi$. The choice
  of $J$ may depend on the class.

[AlgebraicStep.lean](../../LocalPerfectoid/Questions/Q39/AlgebraicStep.lean)
specifies this pullback using the preimages of principal opens and the
reductions of the maps on local rings over $R$. The test has no analytic
input beyond the choice of $(R,\pi)$. There is also an equivalent formulation without sheaves.
[AffineSheaf.lean](../../LocalPerfectoid/Questions/Q39/AffineSheaf.lean)
compares the local fraction sheaf on a chart to the affine structure
sheaf modulo $\pi^{N+1}$. Localization at the center gives the stalk
isomorphism. Each intersection is a principal open in the first
chart, hence acyclic by [Principal.lean](../../LocalPerfectoid/Questions/Q39/Principal.lean).
To identify its sections, take the blowup of $I^k$, for $k$ the
length of the tuple. Its special fibre maps homeomorphically to
$Z_I$ and induces an isomorphism on the fraction sheaves by
[PowerSections.lean](../../LocalPerfectoid/Questions/Q39/PowerSections.lean).
The preimage of the intersection is the single chart for $d_t$.
Consequently its sections are exactly $R[I^k/d_t]/\pi^{N+1}$.
[TupleEquiv.lean](../../LocalPerfectoid/Questions/Q39/TupleEquiv.lean)
identifies cohomology, scalar action, constants and product pullback
with those on the alternating array complex, reduced **before**
taking cohomology. [ArrayTest.lean](../../LocalPerfectoid/Questions/Q39/ArrayTest.lean)
proves the equivalence for each $N$ using only these arrays on the right.

[FixedTest.lean](../../LocalPerfectoid/Questions/Q39/FixedTest.lean)
proves that the test is equivalent to annihilation by $\pi^N$ on
$H^i(X_R,\mathcal O^+)$ for $1\le i\le j+1$. Indeed, write $M^q$ for
integral adic cohomology and $V_t^q$ for cohomology of the sheaf quotient
modulo $\pi^t$. For the bound in degree $q+1$ it suffices to annihilate
$M^{q+1}[\pi^{N+1}]$ by elementwise torsion. This subgroup is the image
of the connecting map from $V_{N+1}^q$. Thus the bound says exactly
that $\pi^N V_{N+1}^q$ lifts to $M^q$. In degree zero all these lifts
are constants in $R$ by integral closedness. In positive degree,
suppose inductively that $\pi^N M^q=0$. Multiplication by $\pi^N$
on $V_{N+1}^q$ factors through $V_1^q$ by reduction followed by the
map induced by multiplication by $\pi^N$. The first image lifts
integrally by the bound in degree $q+1$ and the second map kills all
integral lifts. Conversely vanishing implies liftability. This proves
the assertion by induction, using the special-fibre form of (6).
[Vanishing.lean](../../LocalPerfectoid/Questions/Q39/Vanishing.lean)
checks these maps including the connecting homomorphisms.

Finally, a unit of $B$ in $R$ divides a power of $\pi$ in $R$, since
its inverse times $\pi^m$ tends to zero and $R$ is open. Take a common
exponent in the finite range. Increasing an exponent of zero to one
gives a topologically nilpotent unit too. Hence the existence of the
annihilators in the question is equivalent to success for some $N$.
This version uses the given plus-ring. There is a second test for an open presentation subring as in the special-fibre comparison, without assuming integral closedness.

### Direct comparison of annihilators in Lean

Let $C_f$ be the unaugmented alternating complex on the chart rings.
Write $D_f=C_f/\pi^{N+1}C_f$. For $0\le q\le j$ consider the assertion
that every class of $H^q(D_f)$, multiplied by $\pi^N$, lifts to an
integral cocycle after some product refinement. Here the entire list
$f$ is retained as the first factor.

[LiftChart.lean](../../LocalPerfectoid/Questions/Q39/LiftChart.lean) and
[Divide.lean](../../LocalPerfectoid/Questions/Q39/Divide.lean) show this
is equivalent to eventual vanishing of the $\pi^N$-multiples of
the integral chart classes in degrees $1,\ldots,j+1$.
Indeed $\pi$ is regular in the chart rings. For a representative $a$
of a reduced cocycle, write $da=\pi^{N+1}z$. If the integral test
holds, after refinement $\pi^Nz=db$ and $a-\pi b$ is closed.
This gives the stronger lift $\pi^N(a-\pi b)$. Conversely, if
$\pi^{N+1}[z]=0$, choose such an $a$. Lifting the multiple of its
reduction gives $\pi^N a=u+dv+\pi^{N+1}b$ with $du=0$ after refinement.
Differentiation and regularity give $\pi^Nz=db$. Every positive
degree integral chart class is killed by some power of $\pi$.
Induct on that exponent, applying the induction hypothesis to
$\pi[z]$ first. [Successive.lean](../../LocalPerfectoid/Questions/Q39/Successive.lean)
reassociates products and compares pullbacks, including signs and
repeated entries.

[AnalyticArray.lean](../../LocalPerfectoid/Questions/Q39/AnalyticArray.lean)
maps $H^q(D_f)$ into $H^q(X_R,\mathcal O^+/\pi^{N+1})$ compatibly
with scalars and product refinements. These maps represent every
class and detect zero after refinement. By
[ZeroCoh.lean](../../LocalPerfectoid/Questions/Q39/ZeroCoh.lean)
they commute with integral reduction in degree zero.
[ZeroExtend.lean](../../LocalPerfectoid/Questions/Q39/ZeroExtend.lean)
represents a given integral global section above any prescribed list.

Now suppose the adic bound holds. In positive degrees through $j$,
the scaled analytic reductions vanish, so the lift can be zero after
refinement. In degree zero take an integral analytic lift, represent
it on a product with the original list and detect the vanishing of
the difference on a further refinement. Conversely the stronger lift
from the integral chart test supplies the required analytic lift in
degree zero. In a positive degree its integral class is itself a
$\pi^N$-multiple, so it vanishes after further refinement. This proves
the required vanishing on the analytic reductions.
[ComparisonTest.lean](../../LocalPerfectoid/Questions/Q39/ComparisonTest.lean)
proves the equivalence for the same $N$, and
[AdicCriterion.lean](../../LocalPerfectoid/Questions/Q39/AdicCriterion.lean)
combines it with §5A. This proof does not assert the stronger integral
cohomology isomorphism (3).

[Affinoid.lean](../../LocalPerfectoid/Questions/Q39/Affinoid.lean) proves
that the image of the integral Tate algebra in the given affinoid is
open, bounded and coherent. Its integral closure is the power-bounded
subring. [AffinoidCriterion.lean](../../LocalPerfectoid/Questions/Q39/AffinoidCriterion.lean)
therefore applies the simultaneous equations to the canonical spectrum
directly, without first passing to the reduction. The presentation-free
version in §7 is a separate argument.

### Changing the plus-ring by transferring arrays

The following direct comparison of bounds also works for nonreduced
rings. Let $R,S$ be open subrings of a complete Hausdorff strongly
noetherian Tate ring $B$, consisting of power-bounded elements.
Suppose $uS$ is integral over $R$ and $vR$ over $S$. If the individual
chart test holds over $R$ with multiplier $w$, it holds over $S$ with
multiplier $vwu$ whenever this belongs to $S$.

Indeed, work with finite lists in $B$ generating the unit ideal and
the $R$- or $S$-span of their words of the required lengths.
[Shift.lean](../../LocalPerfectoid/Questions/Q39/Shift.lean) verifies this
description. Express the finitely many entries of the input cycle as
linear combinations over $S$. Adjoining the coefficients multiplied
by $u$ gives a finite $R$-module. Choose generators including $1$ and
scale the entire list by a common power of a pseudouniformizer so
that its products with the old list lie in $R$. Its span remains
stable under all the selected integral multipliers. Thus after product
refinement the cycle multiplied by $u$ has coefficients in the required
powers over $R$, by [Stable.lean](../../LocalPerfectoid/Questions/Q39/Stable.lean).
Use the test there and repeat the transfer for the primitive, using
$v$. [Change.lean](../../LocalPerfectoid/Questions/Q39/Change.lean)
reassociates the three auxiliary lists and proves the desired identity.

A topologically nilpotent element is integral over any open subring,
since some positive power belongs to it. Hence $u,v$ can both be taken
topologically nilpotent units. When $R$ is the image of the integral
Tate algebra, every plus-ring $S$ is integral over $R$, so take $u=1$.
For the canonical plus-ring both scalars can be taken equal to one.
[PlusStep.lean](../../LocalPerfectoid/Questions/Q39/PlusStep.lean)
bounds the loss by one exponent for a general plus-ring and zero for
the canonical one. [PlusCriterion.lean](../../LocalPerfectoid/Questions/Q39/PlusCriterion.lean)
proves independence without assuming boundedness or coherence of
either plus-ring. Its tests quantify over a multiplier in the model
which is a unit in $B$, eliminating the choice of pseudouniformizer.

## 5. Proof of the finite-module criterion

Apply (3) with the presentation ring $R$. By Section 1 the bound for $X_R$ is equivalent to the requested bound on the original adic spectrum. For each $f$, Section 2 and (2) identify $H^i(W_I,\mathcal O)$ with the finitely presented $H^{i+1}(C_{M_f}(f))$ for all $i>0$. If $\pi^N$ kills the limit for $1\le i\le j$, the images of finite sets of generators multiplied by $\pi^N$ vanish at some common further stage, since the system is directed. Write this stage as $fh$. The map on the stabilized complexes is $P_{m,r}$. Thus (1) holds. Conversely (1) kills every class in the indicated colimits after multiplication by the same $\pi^N$, proving the theorem.

In particular (1) only asks for tests between two fixed finite complexes once $f,h$ have been given. It does not require any choice of a representative of a sheaf cohomology class or any adic-space computation.

## 5A. A test at denominator one

There is a shorter variant of (1) over the presentation ring $R$. **Take $m=r=1$ for every $f$ and $h$.** The equivalence uses the freedom to change the auxiliary list. No bound on the shifts of a graded resolution is needed. The test does not assert that a particular blowup has stabilized cohomology at level one.

Here are the precise steps. Fix the scalar $w$ and the upper degree $j$. Write $H_f^i$ for the alternating Čech cohomology of the chart rings, with $C_m^{i+1}(f)$ mapping into Čech degree $i$. Write $E^i_{f,m}=H^{i+1}(C_m^\bullet(f))$, $e_{f,m}:E^i_{f,m}\to H_f^i$ for the fraction map and $\rho_{f,h}$ for restriction along the product refinement.

* **Chart test.** For every admissible $f$ and every $m\ge0$, there is an admissible $h$ such that $w\rho_{f,h}e_{f,m}=0$ simultaneously for $1\le i\le j$.
* **Denominator-one test.** For every admissible $f$ there is an admissible $h$ such that $wP_{1,1}=0$ on $E^i_{f,1}$ simultaneously for $1\le i\le j$.

[Criterion.lean](../../LocalPerfectoid/Questions/Q39/Criterion.lean) proves the equivalence over any coherent ring. The second test implies the first over any commutative ring. Admissibility here means containment of some power of a fixed $\pi$ in the ideal of a finite nonempty list. The case $m=0$ in the chart test can also be deduced from $m=1$ by increasing the exponent.

**The comparison in Lean.** On a tuple $t$ of length $k$ put $d_t=\prod_\nu f_{t_\nu}$. [Charts.lean](../../LocalPerfectoid/Questions/Q39/Charts.lean) uses $R[I^k/d_t]\subset R[1/d_t]$. [Cech.lean](../../LocalPerfectoid/Questions/Q39/Cech.lean) relates this to the degree-zero localization for the Rees algebra of $I^k$ and constructs the face restrictions. For a finite cover all denominators can be made equal in exponent. A finite family of equalities in the localizations holds on the numerators after a further common increase. This applies separately to adjacent swaps, repeated entries, the cycle condition and the boundary equations. Thus the [comparison isomorphism](../../LocalPerfectoid/Questions/Q39/Comparison.lean) $\varinjlim_m E^i_{f,m}\simeq H_f^i$ also works for zero divisors and in characteristic two. [Refinement.lean](../../LocalPerfectoid/Questions/Q39/Refinement.lean) checks $\rho_{f,h} e_{f,m}=e_{fh,r}P_{m,r}$ for every $r\ge m$.

**From the chart test to denominator one.** Over a coherent $R$ the finite levels are [finitely presented](../../LocalPerfectoid/Questions/Q39/Finite.lean). Apply the chart test for $m=1$. Clear the finitely many primitive equations on generators, increasing the common exponent $r$ to work for every requested degree. This gives $wP_{1,r}=0$. For $N\ge r$ with $N>(r-1)\#(fh)$, replace $h$ by the list
$$
 g=\big((f_i h_a)^r v:\ v\text{ a word of length }N-r\text{ in }fh\big).
$$
It generates $(IJ)^N$ by the pigeonhole principle. The [integral homotopy](../../LocalPerfectoid/Questions/Q39/ProductRefinement.lean) converts the primitives to primitives on the full product $fg$ at exponent one, simultaneously for the same degrees. It does not change $w$.

**Recovering every source level.** Conversely fix $f,m$, and choose $N\ge\max(1,m)$ with $N>(m-1)\#f$. Put $g=(f_i^m v)$ with $v$ running through words of length $N-m$ in $f$. Then $(g)=I^N$. Replace a cocycle $x$ at level $m$ by its level-one pullback on $g$, multiplying its numerator by the product of the words in its tuple. Apply the denominator-one test to $g$, obtaining $h$ and primitives on $gh$. In the primitive keep just the row $((i,v),a)$ with $v$ the constant word at $i$, and multiply by $\prod h_a^{N-1}$ over the retained slots. Each differential weight is now $f_i^N h_a^N$. In arity $k$ the new entries lie in $J^{k(N-1)}(I^NJ)^k=(IJ)^{kN}$. Their differential is exactly $wP_{m,N}x$. This [restriction to constant words](../../LocalPerfectoid/Questions/Q39/Diagonal.lean) proves the chart test by naturality.

**Individual classes suffice.** A third equivalent condition permits each class $x\in H_f^i$ to have its own admissible list $h$ with $w\rho_{f,h}x=0$. The chart test implies this by the denominator comparison. For the converse, vanishing persists on replacing $h$ by either $hu$ or $uh$. At a fixed exponent $r$, pull the primitive back by projecting the tuple to the old labels and multiplying its numerator by the product of the new factors to the power $r$. [Further.lean](../../LocalPerfectoid/Questions/Q39/Further.lean) checks the equation and ideal membership. Apply this to finitely many generators of the $E^i_{f,m}$ at the specified $m$ in all the requested degrees. [Pointwise.lean](../../LocalPerfectoid/Questions/Q39/Pointwise.lean) proves that their common product refinement works on the entire source level. The theorem `point_iff_equations` in [Equations.lean](../../LocalPerfectoid/Questions/Q39/Equations.lean) states the conclusion directly for the integral presentation ring.

**Passage to the adic question.** For a family of target modules with linear maps from chart cohomology, `bounded_iff` uses the following two properties.

1. Every target class is represented by some chart class.
2. A chart class maps to zero exactly when it becomes zero after some admissible product refinement.

The proof that the adic groups have these properties is in prose in §§3–4. With these two inputs, Lean proves that annihilation of each group by a power of $\pi$ is equivalent to the array equations for one common $w=\pi^N$. Section 1 treats reduction and change of plus-ring. This argument uses coherence of the presentation ring. It makes no coherence assumption about $B^\circ$ in §6.

## 6. An intrinsic version and the uniform refinement

Here we give a version of the criterion in the abstract ring, as well as the uniformity in $h$ that follows from the finite-module argument. Discard field factors of $A_{\rm red}$, which always pass. Indeed $\operatorname{Spa}(L,L^\circ)$ for a finite field extension $L/K$ consists of a single point, and Section 1 applies to other plus-rings. The remaining connected factors are finite in number. Idempotents belong to every plus-ring by integrality, and the corresponding products are disjoint unions on adic spectra. Work on each of these connected nonfield factors $B$ separately.

Use $S=B^\circ$. Section 7 explains how to recover $S$ from the abstract ring. In the complexes defined at the start of this note replace $R$ by $S$ and define admissibility by generation of the unit ideal in $B$. Take the following test.
$$
\boxed{\begin{gathered}
 \exists w\in S\cap B^\times\ \ \forall f\ \ \exists h\ \
  \forall m\ge1\ \ \exists r\ge m\\
 wP_{m,r}(\ker\partial_{f,m}^k)
      \subseteq\operatorname{im}\partial_{fh,r}^{k-1}
         \qquad (2\le k\le j+1).
\end{gathered}} \tag{7}
$$
Every $h$ works for the full family of classes for this $f$, and each $r$ for all arrays at the chosen $m$. As usual $f,h$ must be admissible. The existence of such a $w$ is equivalent to the existence of a multiplier $\pi^n$ with the same property, by multiplying $w$ by $\pi^n/w\in S$ for $n$ sufficiently large. Hence (7) implies the requested bounds by (2), (3), and Section 1. This direction uses no finiteness assertion about $S$.

To prove the converse, use a presentation ring $R$ as in (1), and choose $a\ge1$ with $\pi^a S\subset R$, possible since $S$ is bounded and $R$ is open. For a list $f$ over $S$, put $f'=\pi^a f$ over $R$. Scaling a list by $\lambda=\pi^a$ is an isomorphism of the complexes over $S$, multiplying degree $k$ at level $m$ by $\lambda^{km}$. This commutes with the product refinements by direct substitution in the formula for $P_{m,r}$.

Condition (1) supplies a single $h$ over $R$ for $f'$. Given any $m$ put $r=\max(m,M_{f'},M_{f'h})$. By stabilization the map $P_{m,r}$ for $f'$ over $R$ has cohomological image killed by $\pi^N$ in all the specified degrees, even if $m<M_{f'}$ since the maps factor through level $\max(m,M_{f'})$ of the source. Now a cocycle over $S$ for $f'$ at level $m$, multiplied by $\pi^a$, is a cocycle over $R$, since
$\pi^a(I'S)^b\subset (I')^b$ for every $b\ge0$ and $I'=(f_i')R$. Apply the test there, extend the solution to $S$, and undo the list scaling in source and target. This proves (7) with $w=\pi^{N+a}$, uniformly over $f$.

## 7. Recovering the ring of power-bounded elements

An independent [proof by interpolation](../Problem39Intrinsic.md) is now formalised. It tests units against a finite list of multipliers simultaneously, works on the nonfield minimal prime quotients and allows all scalars on isolated zero-dimensional components. The arguments below describe other formulas.

Here are two ways to make (7) independent of a choice of valued base. The first is a short intrinsic formula. The second is an independent argument specific to strictly affinoid algebras.

### A formula with roots of units

The companion note gives the following construction. For the reduced connected nonfield $B$ put
$$
 D=\{g\notin B^\times:1+g\text{ admits }n\text{-th roots in }B^\times
                         \text{ for unbounded positive integers }n\},
 \qquad S=\{b\in B:bD\subseteq D\}.
$$
For clarity, the key argument in the strict case is included here. If $g$ has spectral norm below one, the roots exist for all $n$ invertible in the residue field by the formal implicit-function expansion around $1$, whose coefficients are integral. Conversely suppose $g\in D$. Pass to the affinoid $|g|\le1$. Its canonical reduction is a reduced finite-type algebra over the residue field. The element $1+\bar g$ admits roots of unbounded orders there since the chosen roots have norm at most one on this domain. In each irreducible component's function field this forces algebraicity over the residue field. Otherwise one could include the element in a transcendence basis. Its $n$-th root would have degree $n$ over the rational function field by Eisenstein, while that component's function field is finite over it.

Consequently a product of distinct monic irreducible polynomials over the residue field annihilates $\bar g$. The factor $T$ must occur since $g$ has a zero by the affinoid Nullstellensatz. Lifting the polynomial to $TQ(T)$ with $|Q(0)|=1$ gives $|gQ(g)|\le c<1$ throughout this domain. On $|g|<1$ the factor $Q(g)$ has absolute value one, so $|g|\le c$. This gap below one and the zero of $g$ force $|g|\le c$ everywhere. Otherwise a Laurent cut at a radius in $\sqrt{|K^\times|}$ strictly between $c$ and $1$ would give a nontrivial idempotent by affinoid gluing. Thus $D=B^{\circ\circ}\setminus B^\times$.

Choose a nonunit nonzerodivisor $d$ of $B$ by finite prime avoidance at a maximal ideal which is not minimal. Scale it by a small nonzero scalar to lie in $D$. If $bD\subseteq D$, the elements $b^m d$ have spectral norm below one for all $m$. The spectral norm on a reduced affinoid is equivalent to its Banach norm, and multiplication by $d$ has bounded inverse onto its closed image $d B$ by open mapping. Hence $b^m$ is bounded. The reverse inclusion $B^\circ D\subset D$ is immediate. This proves $S=B^\circ$ in the displayed formula. Formula (7) is therefore entirely in abstract ring language.

### Independent verification by norms of units

Suppose $\alpha:B\to B'$ is an abstract ring isomorphism of reduced connected nonfield strict affinoids over possibly different complete nontrivially valued fields $K,K'$. We show directly that it preserves the power-bounded subrings.

Fix a maximal ideal $y$ of $B'$. Choose a domain component $C$ through $y$, of positive dimension since $B'$ is connected and not a field. By Noether normalization it is finite over a Tate algebra
$T=K'\langle U_1,\ldots,U_d\rangle$ with $d\ge1$. Write $r$ for the fraction-field extension degree. Choose a nonconstant monic polynomial $P(U_1)$ of Gauss norm one vanishing at $y$, for example the minimal polynomial of the image of $U_1$. Its coefficients are integral because all conjugates have absolute value at most one. Lift $P$ to $B'$ and then by $\alpha^{-1}$ to $b\in B$.

For every sufficiently small $c\in K$, the $r$ elements $1-cb^m$, $1\le m\le r$, are units by the geometric series. Denote the image of $c$ in $C$ by $u$. Write the fraction-field determinant as
$$
 \det(1-Zu)=1+\sum_{i=1}^r a_i Z^i.
$$
Its coefficients lie in $T$ by integrality and normality of the Tate algebra. For $m=1,\ldots,r$ its value at $Z=P^m$ is a unit of $T$, since the inverse of $1-P^m u$ is integral as well. This unit has value one at $y$, hence Gauss norm one by the description of Tate-algebra units. Thus
$$
                 \left\|\sum_{i=1}^r a_i P^{mi}\right\|_{\rm Gauss}\le1
                  \qquad (1\le m\le r).
$$
The matrix $(P^{mi})_{m,i=1}^r$ has nonzero determinant by Vandermonde, since $P$ is nonconstant. The adjugate and multiplicativity of the Gauss norm give a uniform bound on the $a_i$, independent of $c$. The residue of $u$ at $y$ is a root of the associated monic characteristic polynomial, hence bounded by a constant independent of small $c$.

It follows that the absolute value on $K$ pulled back through $\alpha$ and the residue at $y$ is bounded on a ball. Applying this to $c_0 c^n$ for fixed small $c_0\ne0$ and $|c|\le1$ shows its valuation ring contains $K^\circ$. The pulled-back valuation cannot be trivial, since the residue field at $y$ is finite over the image of $K$ by the Nullstellensatz on $B$, and has a nontrivial valuation extending that of $K'$. Rank one now forces equality of valuation rings. By uniqueness of extension of a complete nonarchimedean valuation to finite extensions, the two residue valuations agree up to equivalence. Since this holds at every maximal ideal, the spectral formula gives $\alpha(B^\circ)=B'^\circ$.

## 8. Arbitrary affinoid radii

[The arbitrary-radius theorem](../../LocalPerfectoid/Questions/Q39/RadiusIntrinsic.lean) proves the same abstract-ring criterion for continuous Banach quotients at any positive real polyradii. It includes nonreduced algebras and isolated field components. The [proof](../Problem39Radii.md#the-intrinsic-unit-test-at-arbitrary-positive-real-radii) uses a finite family of multiplicative norms on each domain component and lifts approximate idempotents. The intrinsic finite-family version also has both denominators one.

The [Lean proof of the simultaneous equations](../Problem39Radii.md) uses finite generation up to one scalar at level one. The following stabilization argument is a separate mathematical proposal.

The order of quantifiers in (7) continues to hold for arbitrary positive polyradii over $K$. We only assert the finite presentation version (1) over a presentation ring of a strict affinoid.

We use the usual facts from [Temkin, Fact 3.1.2.1, Remark 3.1.2.4 and Section 3.4](https://arxiv.org/pdf/1010.2235#page=11). Affinoids are noetherian with closed ideals, their spectral norm $\rho$ is equivalent to the Banach norm in the reduced case, and a free Gauss extension $K_s/K$ makes an affinoid strict. Noetherianity applies after adding any finite number of unit-radius variables. Thus the strongly noetherian form of Tate acyclicity applies in Sections 1, 3 and 4.

Write $C=B\widehat\otimes_K K_s$, where the radii $s_1,\ldots,s_l$ are multiplicatively independent modulo the divisible hull of $|K^\times|$. Elements of $C$ have unique expansions
$$
           z=\sum_{\nu\in\mathbf Z^l} z_\nu U^\nu,\qquad
           \rho(z_\nu)s^\nu\longrightarrow0
$$
off finite sets. Its spectral norm is $\max_\nu \rho(z_\nu)s^\nu$. Indeed using the equivalent spectral norm on $B$ gives this Banach norm by the orthogonal basis of the Gauss field. It is power-multiplicative since it is the supremum over weighted Laurent Gauss seminorms obtained at points of the Berkovich spectrum of $B$. Each of these is multiplicative by the Gauss lemma, first on Laurent polynomials and then by continuity. In particular $C$ is reduced. Write $S=B^\circ$, $S'=C^\circ$. Constant coefficient gives an $S$-linear retraction $S'\to S$.

The root formula of Section 7 still applies. For any affinoid its ordinary reduction embeds into that of a strict free Gauss extension by preservation of spectral seminorms on the original algebra, which follows by taking powers in the isometric scalar extension. The residue field of the Gauss extension is unchanged by independence of the radii. Thus the algebraicity argument in Section 7 holds in the larger finite-type reduction. A nonunit has a zero by nonemptiness of the Berkovich spectrum of its nonzero affinoid quotient. If a connected factor is itself a field, its spectral norm is multiplicative. Indeed it is the maximum of finitely many absolute values by finiteness of the Shilov boundary. Distinct such values are inequivalent since they extend the same nontrivial absolute value. Weak approximation would make the field dense in the product of the respective completions, and completeness for the maximum norm makes the image closed, forcing just one factor. Thus its power-bounded ring is a valuation ring, on which the blowups in (3) are identities.

Fix a nonfield factor and a presentation subring $R'$ of $C$ as in Section 2 over $K_s^\circ$. Choose $a\ge1$ once with $\pi^a S'\subset R'$. For $k\ge2$ write
$$
       T_f(D)=\varinjlim_m H^k(C_m^\bullet(f;D))
$$
for the indicated coefficient ring, suppressing $k$ from the notation. We use two consequences of stabilization.

1. For each admissible $f$ over $S$, the module $T_f(S')$ is killed by some power of $\pi$, possibly depending on $f$, and $\pi^a T_f(S')$ lies in the span of finitely many classes. Indeed scale $f$ to $\pi^a f$ as in Section 6 and multiply the entries by $\pi^a$ to map the complex over $S'$ into the one over $R'$. The return map by inclusion and inverse scaling has composite $\pi^a$. Over $R'$ the limit is finite and elementwise $\pi$-power torsion by (2) and localization at $\pi$.
2. If a class at level $m$ over $S$ vanishes in $T_f(S)$, after multiplying it by $\pi^a$ it vanishes at every level $r\ge\max(m,M_{\pi^a f})$, using the shift bound over $R'$. Pass first to $S'$, apply the same maps to $R'$ and back, use stabilization there, and project to the constant coefficient. This projection respects every complex and transition over $S$ because the lists have entries in $S$.

We claim $\pi^{a+1} T_f(S)$ lies in a finitely generated $S$-submodule of $T_f(S)$. The module $T_f(S)$ is a retract of $T_f(S')$. Choose $b$ with $\pi^b T_f(S')=0$, and let $z$ range over finitely many cocycles representing the spanning classes in assertion 1. It suffices to show that for a fixed such $z$, the constant coefficients of $\pi c z$, for every $c\in S'$, have classes in the span of finitely many fixed classes over $S$.

Suppose $z$ is at level $m$ and let $I=(f_i)S$. Express each entry using the finitely many monomials generating $I^{km}$ and coefficients in $S'$. Choose $\lambda_\nu\in K^\times$ with
$$
           |\pi|s^\nu\le|\lambda_\nu|\le s^\nu .
$$
Then $\lambda_\nu z_\nu$ is a cocycle over $S$, and every entry lies in $\pi^b I^{km}$ for all but finitely many $\nu$, by convergence of the chosen coefficient expansions. Moreover $\pi c_{-\nu}/\lambda_\nu\in S$. The constant coefficient in question is
$$
        \sum_\nu (\pi c_{-\nu}/\lambda_\nu)(\lambda_\nu z_\nu).
$$
The sum outside that fixed finite set is in $\pi^b I^{km}$ entrywise. To see this, sum the convergent coefficients of the fixed monomials after division by $\pi^b$ in the closed subring $S$. The tail divided by $\pi^b$ is itself a cocycle since $\pi$ is regular. Consequently the tail represents zero in $T_f(S)$. This proves the claim.

If $\pi^N$ kills the colimits in (3) over $S$, choose for each $f$ one refinement $fh$ killing the finitely many spanning classes after multiplication by $\pi^N$ in all requested degrees. Then $\pi^{N+a+1}$ kills the image of $T_f(S)$ in $T_{fh}(S)$. By assertion 2 for $fh$, test (7) follows with $w=\pi^{N+2a+1}$ and $r=\max(m,M_{\pi^a(fh)})$. The converse follows from (2) and (3). This proves the same intrinsic criterion for all radii.

## References

* The [Scottish Book, Problem 39](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_39) asks for a ring-theoretic description and records the degree-one connection to seminormality. The reduction step in Section 1 specifies the interpretation if nilpotents are allowed.
* [E. Torti, arXiv:2504.12468](https://arxiv.org/abs/2504.12468), Theorem 1.2, treats normal characteristic-zero affinoids. This proof uses no special-case theorem on positive integral cohomology.
* [B. Zavyalov, *Quotients of admissible formal schemes and adic spaces by finite groups*](https://bogdanzavyalov.com/refs/papers/Quotients.pdf#page=13), Lemma 3.1.6, supplies the finite-presentation input.
* [Stacks Project, §20.19](https://stacks.math.columbia.edu/tag/01FE), Lemmas 20.19.1 and 20.19.3, supplies the cohomological continuity statements.
* For the standard facts on affinoids used here see Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*, Chapters 5–7, and [M. Temkin, *Introduction to Berkovich analytic spaces*](https://arxiv.org/abs/1010.2235), Sections 3.1 and 3.4.
