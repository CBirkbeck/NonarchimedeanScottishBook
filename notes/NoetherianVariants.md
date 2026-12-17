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

**Proposition for review.** Let $A$ be any complete Hausdorff Tate ring
of characteristic $p>0$, with $p$ prime. For every finite tuple
$T=(T_1,\ldots,T_n)$ the following are equivalent.

1. $A$ is $F$-finite.
2. $A\langle T\rangle$ is $F$-finite.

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
