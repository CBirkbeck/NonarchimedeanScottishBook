# Problem 11. An open immersion lost under extension of scalars

**Answer.** No, in classical rigid geometry. There is an admissible open of the closed bidisc over $\mathbf Q_2$ whose inclusion ceases to be an open immersion after extension of the ground field. Both spaces are separated.

We use classical points, meaning maximal ideals of strict affinoid algebras. The distinction matters. An affinoid test map over the larger field can have all its classical points in the extended chart images and still admit no finite subcover by them.

## 1. The field and the domains

Put $k=\mathbf Q_2$. Choose $0<r<1$ such that $r^m\notin |k^\times|$ for every positive integer $m$. Take $L$ to be the completion of $k(t)$ for the Gauss absolute value of radius $r$ and put $y=t\in L$. Then $|y|=r$ and the residue field of $L$ is $\mathbf F_2$.

Indeed, each nonzero polynomial has a unique dominant monomial. Two polynomials with the same positive norm must have their dominant terms in the same degree. Their leading contributions cancel on subtraction because the residue field of $k$ is $\mathbf F_2$. Thus any rational function of norm one differs from $1$ by an element of norm less than one. Approximation gives the same assertion in the completion.

Choose nested intervals $[a_n,b_n]$ with $0<a_n<r<b_n$, whose intersection is $\{r\}$ and whose endpoints belong to $2^{\mathbf Q}$. In $X=\operatorname{Sp} k\langle Y,Z\rangle$ put
$$
 F_n=YZ\prod_{i=1}^{n}(Z^i-1),\qquad
 U_n=\{a_n\le |Y|\le b_n,\ |F_n|\le a_n\},
 \qquad n\ge 0.
$$
These are strict Laurent domains. For instance if $a_n^m=|c|$, we can impose the first and third inequalities using $Y^m/c$ and $F_n^m/c$. On the bidisc,
$$
 |Y|\ge |F_0|\ge |F_1|\ge\cdots .
$$

Let $U$ be the union of these domains on classical points. We must show that for **every** morphism from a strict affinoid into $X$ with classical image contained in $U$, finitely many of the $U_n$ cover the image. This is the admissibility test of [Conrad, *Several approaches to non-archimedean geometry*, Definition 2.2.6](https://archive.math.arizona.edu/swc/aws/2007/ConradNotes11Mar.pdf#page=14). We will also need the necessity of this test for the given atlas to present an open immersion.

## 2. The affinoid test over the smaller field

Let $V=\operatorname{Sp} B\to X$ be such a map. Use the same symbols for the pulled-back functions. Let $W_n$ be the union of the inverse images of $U_0,\ldots,U_n$. For $f\in B$ let $\rho(f)$ denote its supremum seminorm on $V$.

**Stabilisation of maximum loci.** There is an $N$ with the following property for every $f$ of positive supremum. If its maximum locus is contained in some $W_j$, then it is contained in $W_N$.

Indeed, in $B^\circ$ consider the increasing family of ideals
$$
 I_n=\{g\in B^\circ: |g(x)|<1\ \text{for every } x\notin W_n\}.
$$
They contain $B^{\circ\circ}$. The canonical reduction is noetherian by Grauert–Remmert finiteness, so the ideals stabilise at some $N$. For any $f$ of positive supremum a positive power of $\rho(f)$ belongs to $|k^\times|$. Choose $c\in k^\times$ and $m>0$ with $\rho(cf^m)=1$. Membership of $cf^m$ in $I_n$ expresses exactly the required containment of the maximum locus of $f$. This argument also works for nonreduced test algebras.

**Apply this to $F_N$.** Write $s=\rho(F_N)$. We have $s\ne r$, since $r$ is outside the divisible closure of the value group.

If $s<r$, choose $M\ge N$ with $s<a_M$. Every point first covered at an index $j>M$ would have $|Y|\in [a_M,b_M]$ and $|F_M|\le |F_N|\le s<a_M$. It is already covered at $M$.

If $s>r$, choose $M$ with $b_M<s$. Outside $W_M$ a later domain must contain the point, hence $|F_N|\le |Y|\le b_M<s$. Thus the maximum locus of $F_N$ is contained in $W_M$, so also in $W_N$. But on $W_N$ there is some $j\le N$ with $|F_N|\le |F_j|\le a_j<r$. This contradicts attainment of the positive maximum.

Consequently $U$ is an admissible open, covered admissibly by the $U_n$. The source is separated since it is open in a separated space. One can also check the diagonal directly. For any two charts their full intersection maps as a closed immersion into their product by pulling back the diagonal of the bidisc. The Lean proof verifies the surjectivity on coordinate rings.

## 3. The new disc over the larger field

Form the scalar extension by gluing the scalar-extended charts along the extended intersections, as in [Conrad, *Irreducible components of rigid spaces*, §3.1](https://math.stanford.edu/~conrad/papers/irredpaper.pdf#page=18). In the extended bidisc test the map from the closed unit disc given by
$$
 Y=y,\qquad Z=Z.
$$
All classical points of this disc lie in the extended chart images. Each has residue field finite over $L$ and therefore finite residue field for its valuation. If $|Z|<1$ then $|F_0|<r$. If $|Z|=1$ then the residue of $Z$ has finite multiplicative order, say $i$, and $|F_i|<r$. In both cases the inequalities $a_n\uparrow r$ and $|F_n|\downarrow$ give membership in some chart.

No finite initial segment covers the disc. For every $N$ the Gauss norm of
$$
 yZ\prod_{i=1}^{N}(Z^i-1)
$$
is $r$. At a classical point attaining this maximum, every $|F_j|$ with $j\le N$ is at least $r>a_j$. This point escapes all those charts.

If the extended inclusion were an open immersion, its admissible open image would contain the entire classical image of the test disc. The disc map would factor through it. Pulling back the admissible cover of the extended source by its charts would give a finite subcover of the disc, a contradiction. This excludes **every** possible admissible open image, even one defined by a different cover.

## 4. Scope of the formal proof

[ElevenAtlas](../LocalPerfectoid/Questions/Q11/ElevenAtlas.lean) describes the union glued along full intersections by local analytic lifts on finite affinoid covers. Lifts are unique on each piece and agree on overlaps. The theorem identifying open immersion with the affinoid test allows an arbitrary admissible open image, with no restriction on the cardinality or type of its witnessing cover.

[ElevenMain](../LocalPerfectoid/Questions/Q11/ElevenMain.lean) checks the closed diagonals, the mapping property of scalar extension on the bidisc, charts and overlaps, and compatibility with restrictions, as well as the positive and negative tests. The formal language is that of separated Laurent atlases and their functors on strict affinoids. Sections 11 and 12 identify the glued spaces and their scalar extensions in the category of sheaves with representable open atlases.

## 5. Comparison with the strong classical site

[StrongSite.lean](../LocalPerfectoid/Questions/Q11/StrongSite.lean)
uses [Tau Ceti's strong G-topology](https://github.com/TauCetiProject/TauCeti/blob/f2e4a00f16f2b6a94d1826ce71989c0f62a7f8a5/TauCeti/AlgebraicGeometry/Rigid/Affinoid/StrongSite/Basic.lean).
For every countable Laurent atlas in every dimension,
`isOpenImmersion_iff_strongCover` compares the earlier predicate with
the existence of a `StrongAdmissibleOpen` covered by the given charts
in `StrongAdmissibleOpen.strongGTopology`. The theorem
`problem11_strong` gives the counterexample directly with this covering
relation on both sides.

The two directions use different features of the strong site. Given a
finite list covering the image of an affinoid test, pull back the actual
subdomain maps to obtain a finite affinoid refinement of the test space.
Conversely a finite affinoid refinement determines finitely many indices,
one for each refining piece. An upper bound on these indices gives the
finite initial segment in the original test. The latter direction works
for any candidate strong open containing all the charts on which they
are a covering family.

For precision, the classical gluing step formalised in §7 can be expressed
without asserting an equivalence of general categories. Let $G$ be the
ordinary rigid space obtained by gluing the affinoids $U_i$ along the
full intersections $U_i\cap U_j$ with the identity identifications,
and let $j:G\to X$ be the induced map to the polydisc. There are two
implications.

1. If $j$ identifies $G$ with an admissible open $V$, the atlas of $G$
   transports to an admissible cover of $V$ by the $U_i$, with their
   original subdomain maps. In particular $V$ witnesses the strong
   covering predicate, regardless of how $V$ was initially presented.
2. Given a strong open $V$ and such a cover, the morphisms $U_i\to G$
   agree on the pairwise intersections in $V$. They glue to $V\to G$.
   The maps $U_i\to V$ also glue to $G\to V$. Both composites are
   identities because their restrictions to every member of the
   respective admissible covers are identities. This argument glues
   maps of ringed spaces and hence also accounts for the structure
   sheaves. The composite $G\to V\to X$ equals $j$ on each chart.

The argument applies separately to the original and extended diagrams.
Section 7 proves the comparison with pasted G-topologies and sheaves of rings in Lean.

## 6. The union as a sheaf on the strong site

[SheafUnion.lean](../LocalPerfectoid/Questions/Q11/SheafUnion.lean) gives
two more Lean comparisons. They apply to every countable Laurent atlas
of any closed polydisc. The underlying site lemmas work for any saturated
G-topology.

Let $J$ be the Grothendieck topology of the strong site. The sieve $R$
on the whole polydisc consists of the strong opens contained in some
chart. Its $J$-closure consists of the opens covered admissibly by
pieces in $R$. This is the union of the chart subobjects in sheaves
of sets. Indeed a subterminal sheaf here is specified by the opens
where it has a section. They are closed under restriction and local
membership, precisely the conditions of a $J$-closed sieve. Hence taking
the least closed sieve containing the charts gives their union.

An admissible open $V$ gives the principal sieve of opens contained
in $V$. It is closed since covers cover all classical points. Equality
of the union with this principal sieve implies that all the charts
are contained in $V$ and that $V$ admits an admissible refinement by
pieces lying in the charts. Saturation makes the charts an admissible
cover of $V$. Conversely such a cover pulls back to every open inside
$V$, giving equality. The theorem `isOpenImmersion_iff_openUnion`
proves this comparison, and `problem11_union` states the counterexample
using only this closed-sieve equality to express representability of the
union.

Equivalently, one may ask for a strong open containing the charts on
which **every sheaf of sets** has unique gluing for the given family.
The forward implication is the sheaf axiom. In the reverse direction
Mathlib's sheaf of closed sieves detects covering sieves. Applying it
to the sieve generated by the chart inclusions gives an admissible
refinement, and saturation again finishes the proof. This is
`isOpenImmersion_iff_sheaf_gluing`. In particular the counterexample
concerns the ambient classical site itself. The identification of this
description with the construction of a general glued ringed space is
the short gluing argument in §5.

## 7. Pasting and ring sections in Lean

[Paste.lean](../LocalPerfectoid/Questions/Q11/Paste.lean) now constructs the
underlying space in §4 directly. It takes the union on points and equips
each piece with the restriction of the ambient G-topology. Tau Ceti's
`GTopology.paste` implements BGR §9.1.3. The inclusion into the ambient
space is a continuous map of G-spaces, and the pieces always cover the
source admissibly.

[OpenEmbedding.lean](../LocalPerfectoid/Questions/Q11/OpenEmbedding.lean)
proves that this inclusion has a continuous inverse from an admissible
open precisely when the family is an admissible cover of an ambient
open. One direction transports the source cover using the inverse.
In the other direction the image of each pasted open is admissible by
locality on the cover. Locality of covering families proves continuity
of the inverse. The result `problem11_paste` uses the actual strong
classical G-topologies on the bidiscs over both fields.

[Sections.lean](../LocalPerfectoid/Questions/Q11/Sections.lean) constructs
a presheaf of commutative rings from compatible sections on the charts.
[PastedSheaf.lean](../LocalPerfectoid/Questions/Q11/PastedSheaf.lean)
proves the sheaf property on the pasted G-topology. The canonical
comparison is natural under restriction, is bijective on every open
inside a chart, and in the open-embedding case is bijective on every
open of the image. This argument applies to **any** ambient sheaf of
commutative rings, in particular the analytic structure sheaf. The
failure after extension is already detected by the G-topologies.

## 8. Associated analytic sheaves

[AnalyticSheaf.lean](../LocalPerfectoid/Questions/Q11/AnalyticSheaf.lean)
starts with the actual algebras and restriction maps of
`TauCeti.AffinoidSubdomain.presheaf`. Forget to commutative rings, take the
associated sheaf on the weak affinoid site, then extend along Tau Ceti’s
equivalence from the weak to the strong site. Restriction gives the
associated weak sheaf back by a natural isomorphism. The composite
`fromCoordinates` compares original functions with sections of the extension.

[AffinoidSections.lean](../LocalPerfectoid/Questions/Q11/AffinoidSections.lean)
proves this comparison injective on every affinoid. Indeed the finite
subcover of a covering sieve detects equality by faithful flatness. Local
injectivity of sheafification thus gives injectivity. In the other direction,
local surjectivity gives a finite affinoid cover on which any section has
representatives in the original algebras. The representatives on each
member are unique by injectivity.

For both bidiscs `sourceSheaf` glues this particular sheaf on the pasted
space. The morphism `analyticMap` is natural on sections. On every open
inside a chart it is an isomorphism on rings of sections. The theorem
`problem11_analytic` proves that the inclusion is an open embedding with
the corresponding isomorphism on all opens of the image before extension.
After extension even a continuous inverse on an admissible image is
impossible. The base extension here is on charts, intersections and the
maps of the diagram, as in §1–§6.

The construction uses the associated sheaf. Sections 9 and 10 prove
the sheaf property of the original weak presheaf, which turns the
comparison into an isomorphism by `isIso_of_isSheaf`.

## 9. Rational charts for an arbitrary affinoid subdomain

Suppose $A\to B$ represents an affinoid subdomain $V$. [Refine.local_surjective](../LocalPerfectoid/Questions/Q11/Pullback.lean) constructs finitely many rational subdomains $W_j$ of the ambient affinoid with $V\subseteq\bigcup W_j$. For any affinoid mapping into one $W_j$, the pullback of $V$ is represented by a **surjective** algebra map. [Refine.clopen](../LocalPerfectoid/Questions/Q11/Clopen.lean) shows that such a subdomain is cut out by an idempotent.

Choose generators $b_i$ giving $B=A\langle Y\rangle/I$. In the quotient of $B\langle Y\rangle$ by the extended ideal, the two maps from $B$ agree by the universal property. Thus $Y_i-b_i$ is in that ideal. [Diagonal.lean](../LocalPerfectoid/Questions/Q11/Diagonal.lean) approximates the coefficients in an ideal expression by polynomials, absorbs the monomials into $I$ and clears scalars. Including a constant column gives approximate expressions for $Y_i$ as bounded linear combinations of columns that evaluate to elements of $A$ in $B$.

[Simultaneous coefficient control](../LocalPerfectoid/Questions/Q11/Solve.lean) uses finitely many rows. All omitted coefficients of every column are small. Adjoining a small scalar multiple of an identity matrix absorbs the residual errors and guarantees a unit ideal of maximal minors. [Cramer's rule](../LocalPerfectoid/Questions/Q11/Cramer.lean) gives rational charts on which the chosen minor dominates one fixed unit minor and the relevant replaced-column determinants. Maximizing among all minors proves coverage. On the inverse image the generators are constants up to a strictly contracting restricted series in the generators. [Contract.lean](../LocalPerfectoid/Questions/Q11/Contract.lean) proves surjectivity by iteration and closedness.

Finally, if $C\to C/J$ is a surjective subdomain map, $\operatorname{Sp}(C/J^2)$ has the same image as $\operatorname{Sp}(C/J)$. The universal property forces the quotient map to factor through $C/J$, whence $J=J^2$. Finite generation gives an idempotent. This argument includes nonreduced algebras.

[Refine.gerritzen_grauert](../LocalPerfectoid/Questions/Q11/Approx.lean) now gives a finite union of ambient rational domains. On a chart with denominator $g$, approximate the idempotent $e$ of the clopen piece by an algebraic fraction $a/g^k$ with error strictly less than one at every point of the chart. Density of the localization supplies this approximation. Since $e$ takes values zero and one, the piece is characterized there by $|g|^k\le |a|$. The threshold lemma writes the intersection as a single rational domain. Taking the finitely many intersections yields the entire subdomain.

## 10. Tate gluing and the comparison on all affinoids

[Standard.lean](../LocalPerfectoid/Questions/Q11/Standard.lean) and
[Refinement.lean](../LocalPerfectoid/Questions/Q11/Refinement.lean) prove
degree-zero Tate gluing on the classical weak site. Let $V$ be an affinoid
subdomain of a strict affinoid over a complete nontrivially valued
nonarchimedean field. Let $B$ denote its algebra of sections. Given any
finite affinoid cover of $V$, we pull the members back to
$\operatorname{Sp} B$ and apply §9 there. The resulting finite rational
cover admits a refinement in just two stages of standard covers.

Write the rational domains as $R_i$, with finite sets $S_i\subset B$
generating the unit ideal and distinguished elements $g_i\in S_i$.
A point belongs to $R_i$ exactly when $|g_i|$ is nonzero and attains
the maximum on $S_i$. A standard cover for a finite set $T$ generating
the unit ideal consists of the domains of this form with $g$ running
through $T$.

1. Use the standard cover for the set of all products
   $t=\prod_i a_i$ with $a_i\in S_i$. These products generate the unit
   ideal, since at each maximal ideal one can choose every factor
   outside the ideal. Fix a factorisation for each $t$. On its standard
   domain $|t|$ is nonzero. Comparing with the products obtained by
   replacing just the $i$th factor shows that $|a_i|$ attains the
   maximum on $S_i$ simultaneously for all $i$. This is
   `Refine.simultaneous`.
2. On this domain each $a_i$ is a unit in its affinoid algebra, so form
   $r_i=g_i/a_i$. At every classical point all $|r_i|$ are at most
   one, with equality for at least one $i$ by the original cover.
   Thus the $r_i$ generate the unit ideal. On a standard domain where
   $|r_i|$ is maximal, it is one, so the domain lies in $R_i$.
   This is `Refine.ratios`.

The passage from subdomains of $\operatorname{Sp} B$ to subdomains of
the original ambient space uses the universal property of their
representing algebras. It identifies the restriction maps as well as
the rings. In `Refine.relative_glue`, the degree-zero part of Tau Ceti's
`AffinoidSubdomain.quasiIso_cechAugmentation_of_span_eq_top` therefore
gives gluing on either stage of the refinement.

To glue a compatible family on the given cover, consider the property
of a subdomain $X\subseteq V$ that some section on $X$ agrees with the
family on every common subdomain of $X$ and a cover member. This holds
on every piece of the refinement. It passes up a standard cover since
sections on two pieces agree on their intersection after restriction
to its finite cover by the original members. Faithful flatness gives
equality on the intersection, so standard gluing applies. The same
separatedness argument verifies agreement of the glued section with
each original member. The empty domain is treated directly.
The result `Analytic.tate_gluing` gives existence and uniqueness for
the original algebras, including all nilpotent functions.

Every covering sieve in the weak topology contains a finite affinoid
cover. Restricting a compatible family to that cover, gluing, and
checking all other arrows by separatedness proves
`Analytic.coordinates_isSheaf`. Consequently
`Analytic.isIso_fromCoordinates` and
`Analytic.bijective_fromCoordinates` identify the strong analytic sheaf
of §8 with the original coordinate rings on every affinoid subdomain,
naturally under restriction.

## 11. Rigid spaces on the big affinoid site

We use the sheaf definition of classical rigid spaces. The test objects
are all strict affinoids over the ground field. The arrows are opposite
to algebra homomorphisms and the basic covers are finite affinoid
subdomain covers. By §10, a compatible family of homomorphisms into
the rings of a cover glues uniquely. Glue each value and check the
ring operations and scalar action by uniqueness. This proves
`Rigid.points_isSheaf`, including for nonreduced affinoids.

A morphism is an open immersion if its pullback along every affinoid
test is the inclusion of an admissible open. We use Tau Ceti's strong
G-topology for these opens. Explicitly, the morphism is injective on
tests, and after any such pullback the test maps in its image are
exactly those with pointwise image in the indicated open.
`Rigid.Space` is the full category of sheaves admitting a covering by
representable open subspaces. To be a covering, every affinoid test
must locally factor through the charts on a finite affinoid cover.

The functor of §4 gives a sheaf by subcanonicity and locality of the
lifting condition. The Laurent charts give representable open
subspaces. On each test, pull back a finite initial segment covering
its image. The combined Laurent inequalities represent the actual
pairwise pullbacks. The product calculations of §4 then prove closedness
of the diagonal. More generally `Rigid.Atlas.coequalizer` proves the
gluing property against arbitrary rigid targets. On a test, glue the
given maps after local factorisation through charts. The overlap
condition gives independence of the factorisation. Pulling back these
finite covers proves naturality and uniqueness.

`Rigid.open_iff_analytic` identifies the open immersion condition on
these morphisms with open embedding of the pasted strong G-space
equipped with its analytic sheaf. On each chart, overlap and covered
Laurent subdomain, `Analytic.chartSections` identifies the full ring of
analytic sections with its Laurent algebra. These identifications
commute with restriction. With the affinoid topology the resulting
maps on sections satisfy the Banach universal property of scalar
extension (`Analytic.sectionExtension_isBaseChange`).

## 12. The scalar extension functor on these spaces

Let $Q$ be extension of affinoid algebras from $K$ to $L$. In
`Rigid.affinoid_extension` a Tate presentation gives $Q(A)$ by extending
the defining ideal. It represents continuous semilinear homomorphisms
from $A$ to affinoid $L$-algebras. The universal property gives a functor
on all strict affinoids. For a rigid $L$-space $Z$, write $Q^*Z$ for the
presheaf $A\mapsto Z(Q(A))$. Scalar extension of $X$ is characterized by
the bijections
$$
  \operatorname{Hom}_L(X_L,Z) \simeq \operatorname{Nat}(X,Q^*Z).
$$
Indeed a transformation on the right is equivalently an assignment of
a point in $Z(B)$ to each $x\in X(A)$ and continuous semilinear map
$A\to B$, natural under precomposition and postcomposition. Factor
through $Q(A)$ in one direction and use the universal map in the other
(`Rigid.AffineBase.comparison`).

Here is the key check for the pasted atlas. A finite Laurent cover of
$A$ remains a cover after any such map $A\to B$. If a point missed
the cover, choose one violated inequality for each member. Fix
$0<|c|<1$ in $K$. For a violation $|f|>1$, choose $m$ with
$|cf^m|\ge 1$ at the point. For $|g|<1$ choose $m$ with
$|c^{-1}g^m|\le 1$. These new closed inequalities give a nonempty
Laurent domain over $B$. Its algebra receives the corresponding
Laurent fraction algebra over $A$ by termwise coefficient extension
and passage to the quotient. Hence the latter algebra is nonzero,
giving a classical point of the original affinoid outside every member of the cover,
a contradiction. This is `Rigid.Across.cover`. No restriction of a
maximal ideal of $B$ to a maximal ideal of $A$ is needed.

Thus the extended polydisc map carries the original sheaf into the
enlarged atlas. For a test $A\to B$, pull back to $A$ a finite
initial segment of charts covering that test. The same Laurent
inequalities cover $B$, and the maps between the corresponding
Laurent algebras commute with the structure maps. This proves
`Rigid.test_cover`. Relative transformations out of the source are
therefore determined on its charts by separatedness of the target
sheaf. The affine universal property and compatibility on overlaps
supply the desired maps on the enlarged charts, which glue uniquely.
This proves `Rigid.family_universal`.

`Rigid.Extended.scalarExtension` acts on all morphisms between spaces
equipped with representing extensions. Forgetting this choice is full
and faithful, and different choices are canonically isomorphic.
`Rigid.AffineBase.universal` and `Rigid.AffineBase.naturality` give the
displayed characterization and its compatibility with morphisms for
any choice of $Q$. The polydisc and pasted space have these extensions
unconditionally, and `Rigid.scalarExtension_inclusion` computes the
functor on the morphism. Thus `ScottishEleven.problem11_rigid` gives
a separated rigid open immersion whose scalar extension fails to be
open. The proof needs no global existence theorem for extensions of
unrelated rigid spaces. It uses the sheaf definition of rigid spaces
throughout, with the above explicit comparison for these atlases.
