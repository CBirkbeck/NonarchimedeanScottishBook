# Noetherian rings of definition and uniformity

## Problem 7 with strong noetherianity

The [additional question of Alex Mathers, recorded by Kedlaya on 26 April
2022](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_7)
asks about strong noetherianity. It imposes no normality assumption.
The [Birkbeck–Torzewski examples](https://cbirkbeck.github.io/uniform-sheafy-tate-domains/)
provide context for the original question.

**Claim.** For every prime $p$ there is a complete Hausdorff uniform
strongly noetherian Tate domain of characteristic $p$, with a noetherian
ring of definition, having a rational localization with nonzero nilpotents.
In particular it is sheafy and fails to be stably uniform.

Let $k=\mathbf F_p(u_0,u_1,\ldots)$ and write $D_i$ for coefficientwise
partial differentiation with respect to $u_i$ on $k[[X]]$. Put

$$
 S=\{f\in k[[X]]:D_i f=0\text{ for all sufficiently large }i\},
 \qquad g=\sum_{i\ge0}u_i X^{i+1},\qquad R=S[g].
$$

The quantifier in the definition of $S$ is uniform over all coefficients.
This subring contains $k[X]$. If $0\ne a\in S$ and $ac\in S$ for
$c\in k[[X]]$, Leibniz gives $c\in S$. Thus a nonzero element of least
order in any nonzero ideal generates it. Also $S$ is local with
uniformizer $X$ and residue field $k$. We have $g^p\in S$ but
$g\notin\operatorname{Frac} S$ since $D_i g=X^{i+1}$.
Consequently $R$ is a noetherian domain, free over $S$ with basis
$1,g,\ldots,g^{p-1}$. In particular $R/XR=k[g]/(g^p)$, where the
right hand side denotes the truncated polynomial ring. The element
$g$ survives modulo $X$.

Take $A_0=R[[\pi]]$, $A=A_0[1/\pi]$ with the $\pi$-adic lattice
topology. This is a complete Hausdorff uniform Tate domain by the
multiplicative $\pi$-order norm. Its noetherian ring of definition
$A_0$ implies strong noetherianity by completing polynomial rings at
$(\pi)$ and then inverting $\pi$. Hence the Tate acyclicity theorem
applies.

On the rational chart $|X|\le |\pi|$, write $j$ for the restriction.
As $j(X)/j(\pi)$ is power bounded, the series
$h=\sum j(u_i)j(X)^{i+1}$ converges. Writing
$a_n=\sum_{i<n}u_iX^i$, we have in $R$

$$
 (g-Xa_n)^p = X^{pn} b_n,\qquad b_n\in S.
$$

Indeed the quotient in $k[[X]]$ is itself a $p$-th power. The elements
of $S$ are bounded as a family, so $j(g)-h$ has $p$-th power zero.
It is nonzero. Reduction modulo $X$ gives a continuous map

$$
 A\longrightarrow k((\pi))[\epsilon]/(\epsilon^p),\qquad g\mapsto\epsilon.
$$

It extends to the chart because $X/\pi$ goes to zero, and kills $h$.
A nonzero nilpotent in a Hausdorff Tate ring contradicts uniformity,
since all its multiples by negative powers of a pseudouniformizer are
power bounded.

One can avoid identifying any section with a convergent series. In a
uniform chart all $j(g-Xa_n)j(\pi)^{-n}$ would be power bounded by
the displayed identity. Their images modulo $X$ would be bounded,
whereas they are $\pi^{-n}\epsilon$. This argument only needs a
continuous quotient map on the algebraic chart and separatedness of
the target.

## Limits of the construction

For [Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30),
Gabber's comment points to Fujiwara–Kato II.8.3.6 for noetherian stalks
in the case of a noetherian ring of definition. The example above does
not yield a nonnoetherian stalk. In trying to make the Problem 30
example uniform, one may still seek nonreduced rational charts even
over a uniform domain.

For [Problem 37](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_37),
the obstruction here is already present in the base ring. Indeed
$\mathfrak m=(X,g)A$ is maximal with residue field $k((\pi))$.
In the completion of $A_{\mathfrak m}$, the same series in $X$
converges and the same identity shows that the difference from $g$
is nilpotent. The preceding reduction map factors through the local
ring and its completion, as it kills $\mathfrak m^p$ and sends
elements outside $\mathfrak m$ to units. Thus this nilpotent is nonzero.
An excellent reduced local ring has reduced completion by geometric
regularity of the formal fibres. Hence $A$ fails excellence. This
leaves open the variant of Problem 37 requiring both excellence of the
base and a noetherian ring of definition, and also the variant requiring
a uniform excellent base.

## Lean scope

The main-project module
[NonreducedCut.lean](../LocalPerfectoid/Questions/Q37/NonreducedCut.lean)
proves `ScottishThirtySeven.Ramified.uniform_not_stable`. It uses the
construction above at $p=2$, sufficient for the negative answer.
The conclusion includes a noetherian ring of definition, sheafiness,
and a nonzero square-zero element of the completed rational localization
at a single inequality. The argument for arbitrary primes and the local
completion calculation about excellence are mathematical proofs for review.
The separately pinned Problem 7 project is unchanged.

## A positive result under a formal fibre hypothesis

The following argument is for review. It concerns the extra hypotheses
in Problems 7 and 37. Let $R$ be a noetherian ring of definition of a
complete Hausdorff Tate ring $A$. Choose a pseudouniformizer
$\pi\in R$ by taking a power. Thus $R$ is $\pi$-adically complete
and $A=R[1/\pi]$. In this section assume that **$A$ is a G-ring**.
In particular this holds when $A$ is excellent. The special fibre of
$R$ need not be assumed excellent.

1. For every finite tuple $T$, the map $A[T]\to A\langle T\rangle$
   is regular. More precisely it stays regular if the target is replaced
   by the generic fibre of the completion of $R\langle T\rangle$ at
   any maximal ideal.
2. If $A$ is reduced, it is stably uniform.

Here a regular homomorphism means flat with geometrically regular fibres.
We use the standard [G-ring criterion](https://stacks.math.columbia.edu/tag/07GG)
and [excellence of complete noetherian local rings and finite type
algebras over them](https://stacks.math.columbia.edu/tag/07QW).

### Completion at a vertical prime

Write $R^*(\mathfrak p)=\widehat{R_{\mathfrak p}}$.
First we show that

$$
 A\longrightarrow R^*(\mathfrak p)[1/\pi]
$$

is regular for every $\mathfrak p$ containing $\pi$.
Start with a maximal ideal $\mathfrak m$ and put $D=R^*(\mathfrak m)$.
For a maximal ideal of $D[1/\pi]$ let $M$ denote its contraction to
$D$. The complete local domain $C=D/M$ becomes a field on inverting
$\pi$. Thus every nonzero prime contains $\pi$. Every height-one
prime is minimal over $(\pi)$, and there are only finitely many such
primes. Every nonzero nonunit lies in one of these primes by the
principal ideal theorem. Prime avoidance applied to the maximal ideal
now shows that $C$ has dimension one. In particular its maximal ideal
topology equals its $\pi$-adic topology.

The map $R\to C$ is surjective. Its image is dense for the maximal
ideal topology, hence surjective modulo $\pi$. Successively lifting
the digits of any element gives a convergent series in $R$.
For $\mathfrak q=M\cap R$ we therefore have
$R/\mathfrak q=C$, local and already complete. Completing at
$\mathfrak m$ shows $\mathfrak qD=M$. Similarly for each $r>0$,
the ring $R/\mathfrak q^r$ is local and $\pi$-adically complete with
$\mathfrak m$-primary ideal $(\pi)$. Consequently

$$
 R/\mathfrak q^r \simeq D/M^r.
$$

After inverting $\pi$ these are local Artin rings. Thus the completion
of the local ring of $D[1/\pi]$ at our chosen maximal ideal is precisely
the completion of $A_{\mathfrak qA}$, compatibly with the map from
$A$. The latter completion map is regular by the G-ring hypothesis.
Faithfully flat descent along local completion gives regularity at the
chosen maximal ideal. This proves the claim for $\mathfrak m$.

For a general $\mathfrak p\subseteq\mathfrak m$, choose a prime $P$
over $\mathfrak p$ in $D$ by faithful flatness over
$R_{\mathfrak m}$. The local map $R_{\mathfrak p}\to D_P$ is flat,
hence so is its map on completions, which is faithfully flat since it is
local. The map $D_P\to\widehat{D_P}$ is regular by excellence of $D$.
Composing and inverting $\pi$, then descending along
$R^*(\mathfrak p)[1/\pi]\to\widehat{D_P}[1/\pi]$, proves the claim.

### Polynomial charts

Set $B_0=R\langle T\rangle$. For a maximal ideal $N$ of $B_0$
write $\mathfrak p=N\cap R$, and write $N'$ for its contraction to
$R[T]$. Since $N$ contains $\pi$, the completed local ring
$\widehat{(B_0)_N}$ is the completion of $R[T]_{N'}$.
It is also the completion of $R^*(\mathfrak p)[T]$ at the extension
of $N'$. Indeed replacing $R_{\mathfrak p}$ by its completion does
not change the quotients modulo $(N')^r$, which kill
$\mathfrak p^r$. Therefore

$$
 A[T] \longrightarrow R^*(\mathfrak p)[1/\pi][T]
 \longrightarrow \widehat{(B_0)_N}[1/\pi]
$$

is regular. The first arrow is polynomial base change of the previous
result. The second is localization and completion over an excellent
ring, followed by inverting $\pi$. Descent along the faithfully flat
local completion, after inverting $\pi$, proves assertion 1. Here one
can check every prime by choosing a maximal ideal containing its
contraction to $B_0$. It is important that $\mathfrak p$ in the
previous step was allowed to be nonmaximal.

### Rational charts and bounded denominators

Suppose now $A$ reduced. Take any rational chart with numerator tuple
$(f_i)$ and denominator $d$, scaled into $R$. A ring of definition
$S$ for its completed localization is

$$
 S = R\langle T\rangle/(dT_i-f_i)_i
     \quad\text{modulo its }\pi\text{-power torsion}.
$$

Indeed the subring generated by $R$ and the fractions $f_i/d$ in
$A[1/d]$ is the analogous polynomial quotient modulo torsion, since
the $f_i$ generate the unit ideal in $A$. It carries the lattice
topology with neighbourhoods $\pi^n$ times that subring. Completion
is exact on finite modules over the noetherian polynomial ring, and
the torsion ideal is killed by a fixed power. Thus the formula follows
by completing and then inverting $\pi$ to obtain the chart ring.

For every maximal ideal $L$ of $S$, the ring
$D_L=\widehat{S_L}$ is $\pi$-torsion free by flatness. Its generic
fibre is the base change of the map in assertion 1 with completed target
at the preimage of $L$, along

$$
 A[T]\longrightarrow A[T]/(dT_i-f_i)_i=A[1/d].
$$

The source after base change is reduced, so $D_L[1/\pi]$ and hence
$D_L$ are reduced. The complete noetherian local ring $D_L$ is
excellent. Its integral closure within $D_L[1/\pi]$ is therefore
finite, being a submodule of its finite normalization. In particular it
lies in $\pi^{-k}D_L$ for some $k$ depending on $L$.

Write $S'$ for the integral closure of $S$ in $S[1/\pi]$.
The ideals $I_j=\{x\in S:x/\pi^j\in S'\}$ decrease with $j$.
At $L$, the local bound implies $(I_{k+1})_L\subseteq\pi S_L$ by
faithful flatness. For each $j$ this inclusion defines an open locus
since $(I_j+\pi S)/\pi S$ is finite. These increasing opens cover
all maximal ideals, hence all primes. Quasicompactness gives one
$j>0$ with $I_j\subseteq\pi S$. Cancelling factors of $\pi$ one
at a time now gives $S'\subseteq\pi^{1-j}S$. Every power-bounded
element belongs to $S'$, since its powers span an $S$-submodule of
some $\pi^{-n}S$, hence a finite module. This proves uniformity for
each rational localization, as claimed.

For Problem 37 this proves regularity of the passage from polynomials
to restricted series under Gabber's extra hypothesis. It does not
give regularity of the formal fibres **over the restricted series ring
itself**. In particular one cannot cancel a regular map on the source
side of a composite. No conclusion about excellence of that ring is
being assumed.

### Weakening the positive hypothesis for Problem 7

For assertion 2 alone it suffices that the completions of
$A_{\mathfrak q}$ at maximal ideals $\mathfrak q$ of $A$
are reduced. Indeed the comparison with completions at the maximal
ideals of $D[1/\pi]$ then gives reducedness of $D[1/\pi]$ by
faithful flatness. In the passage from $\mathfrak m$ to
$\mathfrak p$, the map from $D_P$ to its completion is still regular.
Thus after inverting $\pi$ its target is reduced, and reducedness
descends to $R^*(\mathfrak p)[1/\pi]$. For the polynomial chart one now
only uses regularity of the second arrow. After imposing the rational
equations its source is $R^*(\mathfrak p)[1/\pi,1/d]$, which is
reduced. The proof of the denominator bound is unchanged.

## Universal catenarity in Problem 37

**Proposition for review.** Suppose $A$ is excellent and has a
noetherian ring of definition $R$ as above. For every finite tuple of
variables $T$, the ring $B=A\langle T\rangle$ is universally catenary.
Consequently Gabber's variant of Problem 37 reduces to quasi-excellence
of $B$. The proof uses regularity over $A$ and does not assume that $B$
is a G-ring.

### Completed local rings over the base

Put $B_0=R\langle T\rangle$. Fix a maximal ideal $M$ of $B$ and write
$Q=M\cap B_0$. We first prove that the map

$$
 A\longrightarrow C=\widehat{B_M}
$$

is regular. We do not require that $M\cap A$ be maximal.

The noetherian domain $B_0/Q$ is complete for $(\pi)$, and inverting
$\pi$ gives a field. Every nonzero prime therefore contains $\pi$.
The height-one primes are minimal over $(\pi)$ and hence finite in
number. Every nonzero nonunit lies in a height-one prime by the
principal ideal theorem. Prime avoidance shows that every maximal
ideal has height one. Thus $(B_0/Q)/\pi$ is Artinian. It is local,
since two or more local factors would give a nontrivial idempotent
lifting by completeness to the domain $B_0/Q$. Write $N$ for the
unique maximal ideal of $B_0$ containing $Q$.

Set $D=\widehat{(B_0)_N}$. For each $r\geq 1$, the ring $B_0/Q^r$ is
local and $\pi$-adically complete, and its maximal ideal is the radical
of $(\pi)$. Its completion at that maximal ideal is itself. Exactness
of completion for finite modules therefore gives

$$
 B_0/Q^r \simeq D/Q^r D,\qquad
 B/M^r \simeq D[1/\pi]/(QD[1/\pi])^r.
$$

In particular $H=QD[1/\pi]$ is maximal. The second isomorphisms are
compatible in $r$, and both sides are local Artin rings. Hence
$C\simeq\widehat{(D[1/\pi])_H}$ as $A$-algebras. By the polynomial
chart argument above, $A[T]\to D[1/\pi]$ is regular. The complete
noetherian local ring $D$ is excellent, so localization and completion
at $H$ give a regular map from $D[1/\pi]$ to $C$. Composition with
$A\to A[T]$ proves the assertion.

### Normalization and dimensions

It suffices to consider the case that $A$ is a domain. Indeed, for
each minimal prime $\mathfrak p$ of $A$, exactness of $\pi$-adic
completion on finite $R[T]$-modules gives

$$
 B/\mathfrak p B
 \simeq (R/(\mathfrak p\cap R))\langle T\rangle[1/\pi]
 \hookrightarrow (A/\mathfrak p)[[T]].
$$

The last map is coefficientwise, so $\mathfrak p B$ is prime.
Every minimal prime of $B$ contains one such extension and hence
equals it. Apply the [minimal-prime criterion for universal
catenarity](https://stacks.math.columbia.edu/tag/0AUP) and use excellence
of the quotients $A/\mathfrak p$.

Assume now that $A$ is a domain. Put $\mathfrak q=M\cap A$,
$L=A_{\mathfrak q}$, $\mathfrak m=\mathfrak q L$, and let $E$ be the
normalization of $L$ in its fraction field. The excellent local domain
$L$ is [Nagata](https://stacks.math.columbia.edu/tag/07QV), so $E$ is
finite over $L$. The local map $L\to C$ is regular by the preceding
argument. Thus

$$
 C\longrightarrow F=C\otimes_L E
$$

is finite and injective, the latter by flatness of $C$ over $L$.
The map $E\to F$ is [regular by finite type base
change](https://stacks.math.columbia.edu/tag/07C1).
Consequently $F$ is [normal by flatness and normality of its
fibres](https://stacks.math.columbia.edu/tag/0C22). As a
[finite algebra over a complete local ring](https://stacks.math.columbia.edu/tag/0325)
it is a product of complete local rings, each a normal domain.

For a maximal ideal $P$ of $F$, let $\mathfrak r=P\cap E$.
Then $P$ lies over the maximal ideal of $C$ and $\mathfrak r$ lies
over $\mathfrak m$. The [dimension formula over a universally
catenary domain](https://stacks.math.columbia.edu/tag/02IJ) gives
$\dim E_{\mathfrak r}=\dim L$, since the fraction fields agree and
the residue extension is finite. The closed fibre of
$E_{\mathfrak r}\to F_P$ is a localization at a maximal ideal of

$$
 (C/\mathfrak m C)\otimes_{\kappa(\mathfrak m)}\kappa(\mathfrak r).
$$

This tensor product is finite and flat over the local ring
$C/\mathfrak m C$. Its local dimension at that maximal ideal is
$\dim(C/\mathfrak m C)$, by the [flat dimension
formula](https://stacks.math.columbia.edu/tag/00ON) and the
zero-dimensional fibre. Applying the same formula to the flat local
maps $E_{\mathfrak r}\to F_P$ and $L\to C$ gives

$$
 \dim F_P=\dim L+\dim(C/\mathfrak m C)=\dim C.
$$

For every minimal prime of $C$, choose a prime of $F$ lying over it.
By incomparability it is minimal in $F$, hence its quotient is one of
the local domain factors just considered. This quotient is finite and
integral over the corresponding component domain of $C$, so their
dimensions agree. Thus $C$ is equidimensional. Since $B_M$ is a domain,
[Ratliff's criterion](https://stacks.math.columbia.edu/tag/0AW6) proves
that $B_M$ is universally catenary. The [local
criterion](https://stacks.math.columbia.edu/tag/0AUN) now gives the
claim for $B$.

The remaining conditions for excellence are geometric regularity of
the formal fibres over $B$ and openness of regular loci for finite
type $B$-algebras. Regularity of $A\to C$ alone does not supply them.

## Finite Frobenius in Problem 37

**Proposition checked in Lean.** Let $A$ be any complete Hausdorff Tate ring
of characteristic $p>0$, with $p$ prime. For every finite tuple
$T=(T_1,\ldots,T_n)$ the following are equivalent.

1. $A$ is $F$-finite.
2. $A\langle T\rangle$ is $F$-finite.

The [equivalence](../LocalPerfectoid/Questions/Q37/FiniteFrobenius.lean)
is `ScottishThirtySeven.finite_frobenius_iff`. The proof uses Tau Ceti’s
open mapping theorem over a Tate ring. We give the coefficient estimate
below as well. The application of Kunz’s theorem and the generic-point
argument are mathematical consequences for review.

Here $F$-finite means that Frobenius is a finite ring map. Equivalently,
the ring is a finite module over its subring of $p$-th powers. This
definition allows nilpotents. If $A$ is also strongly noetherian and
$F$-finite, every $A\langle T\rangle$ is therefore excellent by
[Kunz, *On Noetherian rings of characteristic p*, Theorem 2.5](https://doi.org/10.2307/2374038).
See also [Datta and Smith, §2.6, p. 1064](https://msp.org/ant/2016/10-5/ant-v10-n5-s.pdf#page=128)
for the statement of Kunz's theorem and the fraction field criterion
used below. Strong noetherianity gives exactly the noetherianity needed
to apply that theorem. No noetherian ring of definition or uniformity
hypothesis is required.

### The topology of the restricted series

Choose an open bounded ring of definition $R$ and a topologically
nilpotent unit $\pi$ of $A$ lying in $R$, taking a power if necessary.
The groups $\pi^mR$ for $m\geq 0$ are open and form a neighbourhood
basis of zero by boundedness. Also $A=\bigcup_{m\geq0}\pi^{-m}R$.
The open additive subgroup $R$ is closed, hence complete, and $\pi$
acts injectively on $R$.

Write $R\langle T\rangle$ for the $\pi$-adic completion of $R[T]$.
In the inverse limit of $(R/\pi^mR)[T]$, each coefficient lifts uniquely
to $R$ by completeness and separatedness. At each $m$ only finitely
many coefficients survive modulo $\pi^m$. Conversely these conditions
on the coefficients define a compatible family of polynomials. The
kernel of reduction at $m$ is $\pi^mR\langle T\rangle$, since dividing
all coefficients in $\pi^mR$ by $\pi^m$ still gives a null family in
$R$. In particular, this description does not use exactness of
completion for modules over nonnoetherian rings.

Every null family in $A$ has all but finitely many entries in $R$,
so multiplying by a single power of $\pi$ puts the whole family in $R$.
Thus the ring of restricted series with coefficients in $A$ is

$$
 B=R\langle T\rangle[1/\pi]
   =\left\{\sum_{\nu\in\mathbf N^n} a_\nu T^\nu :
      a_\nu\in A,\quad a_\nu\longrightarrow 0\right\}.
$$

The topology at unit weights has zero neighbourhood basis
$\pi^mR\langle T\rangle$, requiring all coefficients to lie in
$\pi^mR$. This ring is Hausdorff and complete, since every Cauchy net
is eventually in a translate of the complete open subgroup
$R\langle T\rangle$. Polynomials are dense by truncation. In particular
the separated completion in Tau Ceti's
`restrictedMvPowerSeriesCompletion` gives this same ring, as in
`restrictedMvPowerSeriesCompletionEquiv`.

### Lifting small coefficients

Assume $A$ is $F$-finite. Choose $b_1,\ldots,b_r$ generating $A$ over
$A^p$ and form the continuous additive surjection

$$
 F:A^r\longrightarrow A,\qquad F(z)=\sum_{i=1}^r b_i z_i^p.
$$

We need lifts that tend to zero whenever the coefficients do. In
particular we must control the lifts simultaneously for every
coefficient of a series. Put $H=F(R^r)$. The identity
$F(\pi^m z)=\pi^{pm}F(z)$ holds for every integer $m$, so

$$
 A=\bigcup_{m\geq0}\pi^{-pm} H.
$$

The countable basis above defines a complete translation-invariant
metric on $A$, for example by using the nested subgroups $\pi^mR$
for $m\in\mathbf Z$. The Baire category theorem applied to the closures
in this union shows that $\overline H$ has nonempty interior. Being a
subgroup it contains some $\pi^kR$ with $k\geq0$.

In fact $\pi^kR\subseteq H$. Starting with $a_0\in\pi^kR$, choose
$z_j\in R^r$ recursively so that

$$
 a_j-F(z_j)\in\pi^{k+p}R,\qquad
 a_{j+1}=\pi^{-p}(a_j-F(z_j))\in\pi^kR.
$$

This is possible at every step by the closure inclusion. For $N\geq1$,

$$
 a_0=F\left(\sum_{j=0}^{N-1}\pi^j z_j\right)+\pi^{pN}a_N.
$$

The sum converges in $R^r$ and the last term tends to zero. Continuity
of $F$ proves the inclusion. Scaling gives
$\pi^{k+pm}R\subseteq F(\pi^mR^r)$ for every $m\in\mathbf Z$.

For a null family $(a_\nu)$, lift zero to zero. For $a_\nu\ne0$ choose
the largest integer $m_\nu$ with $a_\nu\in\pi^{k+pm_\nu}R$.
Exhaustion and separatedness ensure that this integer exists.
Choose $z_\nu\in\pi^{m_\nu}R^r$ with $F(z_\nu)=a_\nu$.
For every fixed $m$, all but finitely many nonzero entries have
$m_\nu\geq m$, so the lifts form a null family.

### Grouping exponents

Let $f=\sum_\nu a_\nu T^\nu\in B$. For each
$\alpha\in\{0,\ldots,p-1\}^n$ and each $i$, put

$$
 g_{i,\alpha}=\sum_{\mu\in\mathbf N^n}
     (z_{p\mu+\alpha})_i T^\mu\in B.
$$

Frobenius is continuous and additive, so applying it to polynomial
truncations and passing to the limit gives

$$
 f=\sum_{i,\alpha} b_i T^\alpha g_{i,\alpha}^{\,p}.
$$

Thus $B$ is generated by at most $rp^n$ elements over $B^p$. The
converse follows by evaluating at $T=0$, since the images of a finite
set of Frobenius module generators generate any quotient in the same
sense.

### A criterion on the generic points

For an excellent $A$ of characteristic $p$, it suffices that each
minimal prime $\mathfrak p$ have $F$-finite residue field, meaning that
$K=\operatorname{Frac}(A/\mathfrak p)$ satisfies $[K:K^p]<\infty$.
Indeed, put $D=A/\mathfrak p$. Its integral closure in $K^{1/p}$ is
finite over $D$ by the [Nagata property](https://stacks.math.columbia.edu/tag/07QV).
It contains $D^{1/p}$, a finite $D$-module by noetherianity. Taking
$p$-th powers identifies this module with $D$ endowed with scalar
action through Frobenius.

For clarity, write $F_*M$ for restriction of scalars on an $A$-module
$M$ along Frobenius. The injection of $A_{\mathrm{red}}$ into the finite
product of the $A/\mathfrak p$ over the minimal primes remains injective
after $F_*$. Hence $F_*A_{\mathrm{red}}$ is a finite $A$-module.
For the nilradical $I$ each $I^j/I^{j+1}$ is a finite
$A_{\mathrm{red}}$-module, so its restriction of scalars is a quotient
of a finite sum of copies of $F_*A_{\mathrm{red}}$. The finite
filtration by powers of $I$ and exactness of $F_*$ now give finiteness
of $F_*A$. This proves the positive case of Problem 37 under the stated
condition on the generic points, including for nonreduced bases.

## Horizontal primes in Problem 37

**Theorem for review.** Suppose the complete Hausdorff Tate ring $A$ is
excellent and admits a noetherian ring of definition $R$. If $A$ has
dimension at most one and its minimal primes have residue fields of
characteristic zero, then $A\langle T_1,\ldots,T_n\rangle$ is excellent
for **every finite number of variables**. This allows mixed
characteristic and nilpotents. In particular the one-variable conclusion
also holds for every quotient of such a Tate algebra, including
higher-dimensional bases. Indeed adding another variable commutes with
taking the quotient by exactness of completion on finite modules over
the noetherian ring of definition.

More generally, the conclusion holds if each minimal component
$A/\mathfrak a$ satisfies at least one of the following conditions.

1. It is a field.
2. It has dimension at most one and fraction field of characteristic zero.
3. Its fraction field has prime characteristic and is $F$-finite.

We prove the theorem one prime at a time. Lean checks the derivative
test below, [finite Frobenius](#finite-frobenius-in-problem-37) and
the [Jacobian lower bound from a finite fibre](#jacobian-rank-and-specialization).
The choice of normalization coordinates, the dimension and regularity
comparisons and the applications of excellence criteria are mathematical
proofs for review. We treat one variable first, so in
the next two subsections $B=A\langle T\rangle$.

### The derivative test

For this step $A$ can be **any** complete Hausdorff strongly noetherian
Tate ring. For $P\in\operatorname{Spec} B$ write $q=P\cap A$. Assume
that $\kappa(P)$ has characteristic zero. If $P\ne qB$, there is
$f\in P$ with $f'\notin P$. See the [Lean
proof](../LocalPerfectoid/Questions/Q37/Horizontal.lean).

Suppose instead that $P$ is stable under $D=d/dT$. For
$f=\sum_{i\geq 0} a_i T^i\in P$ put

$$
 E_N(f)=a_0+(-1)^N\sum_{i\geq 1}\binom{i-1}{N}a_iT^i .
$$

Every open additive subgroup of $A$ is stable under integer multiples,
so each series is restricted and $E_N(f)\to a_0$ in $B$. Indeed all
terms in degrees $1$ through $N$ vanish and the remaining tail is
uniformly small. Coefficient comparison gives $E_0(f)=f$ and

$$
 (N+1) E_{N+1}(f)=(N+1)E_N(f)-T D(E_N(f)).
$$

Since $N+1\notin P$, every $E_N(f)$ belongs to $P$. This argument works
without inverting any integer in $A$. Ideals of $B$ are closed, so
$a_0\in P$. Applying the same conclusion to successive derivatives gives
$i!a_i\in P$, hence $a_i\in q$ for all $i$. The closed finitely generated
ideal $q$ extends to precisely the series with coefficients in $q$ by
the open mapping theorem on a finite free module surjecting onto $q$.
This proves $P=qB$, a contradiction.

### Formal fibres in relative heights zero and one

Return to the excellent base with a noetherian ring of definition. Put
$A'=A/q$, $B'=B/qB=A'\langle T\rangle$, and $P'=P/qB$. Here $B'$ is a
domain by coefficientwise inclusion into $A'[[T]]$. We show the following
for any $P$ with $\operatorname{char}\kappa(P)=0$ and
$\operatorname{ht} P'\leq 1$, without a bound on $\dim A$.

* For every maximal $M\supseteq P$ the formal fibre
  $\widehat{B_M}\otimes_B\kappa(P)$ is geometrically regular.
* The domain $B/P$ has a nonempty regular open subset.

Write $C=\widehat{B_M}$ and $C'=C/qC$. By the [completed local ring
argument](#completed-local-rings-over-the-base), $A\to C$ is regular.
In particular $C'\otimes_{A'}\operatorname{Frac}(A')$ is regular.
For any $H\in\operatorname{Spec} C'$ over $P'$, the local ring $C'_H$
is regular since $P'\cap A'=0$. If $P'=0$ this already proves regularity
of the formal fibre.

Now suppose $\operatorname{ht} P'=1$. The map $A'\to B'$ is regular by
the [polynomial chart argument](#polynomial-charts) and base change.
Thus $B'_{P'}$ is regular of dimension one. Choose $f$ by the derivative
test, and write $g$ for its image in $B'$. Formal differentiation
descends to $B'$ and extends to its localizations. It sends the square
of the maximal ideal of $B'_{P'}$ into that maximal ideal. Consequently
$g$ generates $P'B'_{P'}$ since $D(g)\notin P'$.

We also need differentiation **on the completed local ring**.
The derivation on $B'_{M/qB}$ sends the $r$-th power of the maximal
ideal into its $(r-1)$-st power for every $r\geq1$, by Leibniz.
It therefore extends by continuity to its completion $C'$ and then
by the quotient rule to $C'_H$. The derivative of $g$ is a unit there.
Hence $g\notin (HC'_H)^2$, and $P'C'_H=gC'_H$. Quotienting the regular
local ring $C'_H$ by this parameter proves regularity of the formal
fibre at $H$. In both cases the base field $\kappa(P)$ has characteristic
zero, so regularity gives geometric regularity.

For the second assertion choose a nonempty regular principal open of
$\operatorname{Spec} A'$ by excellence. Its preimage in
$\operatorname{Spec} B'$ contains $P'$ and is regular because the map
is regular. This suffices when $P'=0$. In height one shrink the open
around $P'$ so that $D(g)$ is invertible and $P'$ is generated by $g$.
The latter is possible by finite generation and the calculation at
$P'$. At every point of $V(P')$ in this open the same derivative
calculation shows that $g$ is a regular parameter. This gives the
required regular open of $\operatorname{Spec}(B/P)$.

### Dimension bound

For any quotient domain $A'=A/q$ of dimension at most one put
$R'=R/(q\cap R)$, a noetherian ring complete for $(\pi)$ with
$A'=R'[1/\pi]$. Then $\dim R'\leq 2$. Indeed, if there were a chain
$0\subsetneq p_1\subsetneq p_2\subsetneq p_3$, choose a height-one
prime $r\subset p_2$ avoiding $\pi$. Such a prime exists by picking
an element in $p_2$ outside the finitely many height-one primes over
$\pi$ and outside zero, and taking a minimal prime of this element
inside $p_2$. Repeating in $R'/r$ below $p_3/r$ gives a length-two
chain avoiding $\pi$, impossible in $A'$.

It follows that $R'\langle T\rangle$ has dimension at most three.
Each of its maximal ideals contains $\pi$ and the completed local ring
there equals the corresponding completed local ring of $R'[T]$, whose
dimension is at most three. Inverting $\pi$ drops this upper bound
to two since every prime avoiding $\pi$ is strictly contained in a
maximal ideal. Thus for $P$ nonmaximal, $P'$ has height at most one.

### Jacobian rank and specialization

Now take $B=A\langle T_1,\ldots,T_n\rangle$. As before, for a prime
$P$ we may pass to $A/(P\cap A)$ and the corresponding quotient of $B$
when studying the formal fibre and the regular locus of $B/P$. In this
subsection and the next, use $A,R,B,P$ for these new rings and prime.
Thus $A$ is a domain, $R\subset A$, and $P\cap A=0$. Assume that
$\operatorname{Frac} A$ has characteristic zero. Put

$$
 S=B/P,\qquad r=\operatorname{ht} P,\qquad
 j=\operatorname{rank}_{\operatorname{Frac} S}
       \big( (\partial f/\partial T_i\bmod P)_{1\le i\le n}: f\in P\big).
$$

The rank is the dimension spanned by the indicated rows. We have
$j\le r$ since they factor through $PB_P/(PB_P)^2$ and $B_P$ is
regular by regularity over $A$. Equality suffices for both conclusions of
the [formal fibre argument](#formal-fibres-in-relative-heights-zero-and-one).
Indeed choose $r$ elements of $P$ giving a nonvanishing minor. They
generate $PB_P$ by the cotangent space calculation. In every local ring
of $\widehat{B_M}$ above $P$, the same minor is invertible and all
partial derivatives extend as before. Thus the $r$ elements are
independent modulo the square of the maximal ideal, and cutting out the
formal fibre by them preserves regularity. The same calculation on a
regular open containing $P$ where they generate $P$ and the minor is
invertible gives a nonempty regular open of $\operatorname{Spec} S$.

**Specialization criterion.** In any dimension, $j=r$ if there is a
maximal ideal $\mathfrak m$ of $A$ such that

$$
          S/\mathfrak m S\ne 0,\qquad
          d=\dim(S/\mathfrak m S)\le n-r .
$$

First we check the topology on the coefficient field. If $C$ is a
one-dimensional complete noetherian local domain with $\pi$ a nonzero
nonunit, its normalization $V$ is finite by excellence, local by
henselianity and hence a complete discrete valuation ring. The
finite module $V/C$ vanishes on inverting $\pi$, so
$\pi^e V\subset C\subset V$ for some $e$. Consequently $C[1/\pi]$
has precisely the complete nonarchimedean field topology for the
lattice $C$. This applies to $K=A/\mathfrak m$ by taking
$C=R/(\mathfrak m\cap R)$ and using the
[one-dimensional quotient argument](#completed-local-rings-over-the-base).
Exactness of completion after polynomial extension thus gives
$B/\mathfrak mB=K\langle T_1,\ldots,T_n\rangle$ with the usual
restricted series.

Over any such field, a nonzero quotient of this Tate algebra of
dimension $d$ is finite over a Tate algebra on $d$ transformed
coordinates $L=(L_1,\ldots,L_d)$. The coordinates can be chosen by
polynomial changes with integer coefficients and polynomial inverses.
Indeed for a nonzero relation scale it to Gauss norm one, then replace
$T_i$ for $i<n$ by $T_i+T_n^{a_i}$, with powers separating the
monomials of the nonzero reduction. The transformed reduction has
constant nonzero leading coefficient in $T_n$. Weierstrass division
gives finiteness over the image of the algebra on the first $n-1$
coordinates. This image still has dimension $d$ by integrality.
Iterate until the map is injective, using that the Tate algebra on
$s$ coordinates has dimension $s$. In particular all these changes
lift to restricted series over $A$.

**Rank bound in Lean.** The [restricted algebra theorem](../LocalPerfectoid/Questions/Q37/RestrictedRank.lean)
works over any complete Hausdorff strongly noetherian Tate ring. Assume
$S=B/P$ is a domain of characteristic zero. Choose any $d$ elements
$L_i$ of $B$, and let $C$ be the closure of the polynomial algebra
they generate over $A$. If $S/IS$ is nonzero and finite over $C$ for
some ideal $I$ of $C$, then $n\le j+d$. In particular one can take
$I=\mathfrak m C$ for an ideal of the base. The normalization above
gives exactly the required finiteness in the specialization criterion,
and $d\le n-r$ then gives $j\ge r$.

Suppose $j+d<n$. Adjoin the $d$ rows for $L$ to the Jacobian rows,
take a nonzero column in their common kernel and clear denominators.
The [resulting derivation](../LocalPerfectoid/Questions/Q37/GenericRank.lean)
$D:S\to S$ is nonzero on some $T_i$. It kills $C$ by continuity of
the partial derivatives in the restricted topology and closedness of $P$.

The [operator argument](../LocalPerfectoid/Questions/Q37/GenericSpecialization.lean)
uses the $I$-adic completed module $M=\widehat S$. Lifting module
generators of $S/IS$ and correcting the error successively in $I^k S$
shows $M$ is finite over $\widehat C$. Multiplication gives a faithful
action $f:S\to\operatorname{End}_{\widehat C}(M)$. Indeed $S$ is a
noetherian domain and $IS$ is proper, so $\bigcap_k I^kS=0$. The
$C$-linear operator $D$ extends to $u$ on $M$, satisfying
$$
                [u,f(x)]=f(Dx).
$$
Choose a monic relation for $f(x)$ by Cayley–Hamilton. More generally,
if $y\ne 0$ and $f(y)P(f(x))=0$, take the commutator with $u$ and
multiply on the left by $f(y)$. Since all multiplication operators
commute, the term involving $D y$ disappears and we obtain
$$
                 f(y^2 D x) P'(f(x))=0 .
$$
Starting with $y=1$, if $D x\ne0$ then the multipliers remain nonzero.
The last polynomial is a nonzero factorial, contradicting faithfulness.
This gives the rank bound without a flatness or reducedness requirement
on the completion.

There is also a proof on minimal components.
The [Lean calculation](../LocalPerfectoid/Questions/Q37/GenericDerivative.lean)
works directly on a possibly nonreduced ambient ring with a minimal
prime $H$ of residue characteristic zero. For $x\in H$ take the least
$n$ with $s x^n=0$ for some $s\notin H$, which exists by localization
at $H$. If $Dx\notin H$, differentiating gives
$(n s Dx+x Ds)x^{n-1}=0$ with the first factor outside $H$. This
contradicts minimality. Now take $y$ integral modulo $H$ over a ring
killed by $D$. If $Dy\notin H$, each successive formal derivative
of a monic integral relation for $y$ still vanishes at $y$ modulo $H$.
The last constant is a factorial, a contradiction. The result
`zero_on_source` applies this argument to the injected copy of $S$.

### The two types of center in dimension one

Assume $\dim A=1$. As in the dimension bound above, $\dim R\le 2$
and $\dim B\le n+1$ by completing at maximal ideals and inverting
$\pi$. Hence $\dim S\le n+1-r$. If any maximal ideal of $B$
containing $P$ lies above a maximal ideal $\mathfrak m$ of $A$,
then $\mathfrak m S$ is proper and contains a nonzero element since
$\mathfrak m\ne 0$ and $S$ contains $A$. Thus
$\dim(S/\mathfrak m S)\le n-r$ and the criterion applies.

Fix any maximal ideal $M\supset P$ of $B$. Put
$B_0=R\langle T_1,\ldots,T_n\rangle$, $M_0=M\cap B_0$ and let $N$
be the unique maximal ideal of $B_0$ containing $M_0$, as in the
[completed local ring argument](#completed-local-rings-over-the-base).
Put $\mathfrak p=N\cap R$. If $\mathfrak p$ is maximal then
$B_0/N$ is finite over $R/\mathfrak p$ by Zariski's lemma.
The local Artin ring $B_0/(M_0,\pi)$ is finite over $R$ by its
finite length filtration. Lifting generators by $\pi$-adic completeness
shows $B_0/M_0$ is finite over $R$. Hence $M\cap A$ is maximal
and we are in the preceding case.

Suppose $\mathfrak p$ is nonmaximal. It has height one since it
contains $\pi$ and $\dim R\le 2$. The field $B_0/N$ is a finitely
generated algebra over $R/\mathfrak p$. There is $u\notin\mathfrak p$
such that $(R/\mathfrak p)[1/u]$ is a field. Indeed the extension
over $\operatorname{Frac}(R/\mathfrak p)$ is finite by Zariski's
lemma, so clearing denominators makes the generators integral, and
a subring over which a field is integral is a field. Multiply $u$
by elements of every other minimal prime over $\pi$ chosen outside
$\mathfrak p$. Now $(R/\pi^k)[1/u]$ is Artinian local at
$\mathfrak p$ for every $k>0$. Consequently

$$
 D=\widehat{R[1/u]}^{\,(\pi)}=\widehat{R_{\mathfrak p}},\qquad
 E=D[1/\pi].
$$

Here the completion on the right is for the maximal ideal, whose
topology equals the $\pi$-adic topology in $R_{\mathfrak p}$.
The complete local ring $D$ has dimension one, and $\pi$ is a
nonzerodivisor by flatness. Thus $E$ is Artinian. Every prime of
$E$ contracts to zero in $A$ by flatness and going down. By
[regularity at vertical primes](#completion-at-a-vertical-prime)
$A\to E$ is regular, so $E$ is reduced and is a finite product
of fields of characteristic zero. This uses the initial passage
to the domain $A/(P\cap A)$.

For each minimal prime $H$ of $D$ the domain $D/H$ has dimension
one, since $\pi\notin H$. Its normalization $V_H$ is a complete
DVR as above. The injection $D\hookrightarrow\prod_H V_H$ uses
that $D$ embeds in the reduced ring $E$. Its cokernel is finite
and vanishes after inverting $\pi$. Hence the topology on $E$ is
the product of the complete valued field topologies, by the same
two lattice inclusions as for $K$.

Now set
$$
 B^*=\widehat{B_0[1/u]}^{\,(\pi)}[1/\pi]
       =D\langle T_1,\ldots,T_n\rangle[1/\pi]
       =E\langle T_1,\ldots,T_n\rangle .
$$
The first equality follows modulo $\pi^k$ for every $k$, the
second from the topology just checked. The map $B\to B^*$ is
flat by localization and noetherian completion. The ideal $PB^*$
is proper. Indeed $B_0/(P\cap B_0)$ remains nonzero modulo $\pi$
after inverting $u$ since $N$ survives. Its localized completion
is therefore nonzero, and $\pi$ remains a nonzerodivisor by
flatness. Inverting $\pi$ and using exactness on finite modules
gives $B^*/PB^*\ne0$.

Take a minimal prime $H$ over $PB^*$. Flatness gives $H\cap B=P$
and $\operatorname{ht}H\ge r$. The domain $B^*/H$ is a quotient of
a Tate algebra in $n$ variables over one of the fields just described,
so it has dimension $d\le n-r$. Normalize it over $d$ polynomially
transformed coordinates $L$ as before. If $j<r$ choose the same
kind of nonzero column over $S$ annihilating both the Jacobian rows
and the rows for $L$. The combination of partial derivatives extends
to $B^*$ with coefficients lifted from $S$ to $B$. It preserves
$PB^*$ by Leibniz, kills $E\langle L\rangle$ and descends modulo
$H$ by the minimal prime argument on $B^*/PB^*$. The resulting
derivation is nonzero since $S$ injects into $B^*/H$. Finiteness
over the image of $E\langle L\rangle$ again contradicts generic
separability. This proves $j=r$ in the second case as well.

### Conclusion for any finite number of variables

Restore the original $A$ and notation $q=P\cap A$, $A'=A/q$,
$R'=R/(q\cap R)$ and $B'=B/qB=A'\langle T_1,\ldots,T_n\rangle$.
If $A'$ is a field, $R'$ is complete local of dimension one by the
[argument for maximal ideals](#completed-local-rings-over-the-base).
Thus $R'[T_1,\ldots,T_n]$ is excellent and its $(\pi)$-adic completion is
quasi-excellent by the [completion theorem of Gabber, as proved by
Kurano and Shimomoto](https://arxiv.org/abs/1609.09246). Consequently
$B'$ is quasi-excellent. If $A'$ is a quotient of a component as in
case 3, finite Frobenius on that component passes to $A'$, then to
$B'$ by the series theorem. Kunz gives excellence of $B'$.

For each $P$ with $B'$ quasi-excellent we get geometrically regular
formal fibres at $P$ from $B'$ since completion commutes with the
quotient by $qB$. Every finite domain over $B/P$ also has a nonempty
regular open by J-2 for $B'$. For $P$ maximal both requirements are
automatic since $B/P$ is a field. Every remaining $P$ has a
characteristic-zero residue field, as $q$ must then be minimal on
a component as in case 2. The rank calculation and the formal fibre
argument above settle these primes. In characteristic zero the only finite
purely inseparable extension of $\kappa(P)$ is the trivial one.

The [G-ring criterion](https://stacks.math.columbia.edu/tag/07GG)
and the [J-2 criterion via finite purely inseparable
extensions](https://stacks.math.columbia.edu/tag/07P6) now give
quasi-excellence. [Universal catenarity](#universal-catenarity-in-problem-37)
proves excellence.

### Why a height bound alone does not suffice in larger dimension

Even for an ordinary affinoid in characteristic zero the height of
a prime over zero can exceed the number of new variables. Take
$K=\mathbf Q((\pi))$, $A=K\langle x,y\rangle$ and
$$
 N_i=2^{i^2},\qquad f(T)=\sum_{i\ge1}\pi^i T^{N_i},\qquad
 P=(x-\pi T,y-f(T))\subset A\langle T\rangle .
$$
This prime has height two by the evident chain and the height theorem.
Its quotient is $K\langle T\rangle$, so it is nonmaximal.

To see $P\cap A=0$, suppose $0\ne g(x,y)$ gives a relation.
The nonzero series $g(\pi T,Y+f(T))$ has positive order $a$ in $Y$.
Replacing $g$ by its $(a-1)$-st derivative in $y$ gives another
relation with $g_y(\pi T,f(T))\ne0$. Scale the new $g$ to have
integral coefficients. Choose $d$ such that the coefficient of $T^d$
in $g_y(\pi T,f(T))$ has finite $\pi$-order $c$. Write $f_{<n}$
for the truncation to indices below $n$. Modulo $\pi^{n+c+1}$
the degree of $g(\pi T,f_{<n}(T))$ is at most $(n+c)N_{n-1}$,
since both arguments are divisible by $\pi$. For large $n$ this
is less than $N_n$. But in degree $N_n+d$ the linear Taylor
correction is $\pi^n[T^d]g_y(\pi T,f(T))$ and it survives modulo
$\pi^{n+c+1}$. Terms of order at least two in the correction vanish
since $2n\ge n+c+1$, and $N_{n+1}>N_n+d$ excludes later indices.
This contradicts the relation.

Thus the specialization criterion need not apply for a given
presentation in larger dimension. Here one can use the presentation
over $K$ instead. For general bases a way of handling such primes
is still missing. In positive characteristic with infinite $p$-rank,
one must also control purely inseparable residue extensions.
