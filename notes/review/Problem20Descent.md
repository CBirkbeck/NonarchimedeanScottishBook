# Problem 20. Descent of one equation at a time

This gives a shorter route through the nonsplit case of the
[research argument](Problem20.md). The Lean proof is organized as follows.
[TwentyDescentSwan.lean](../../LocalPerfectoid/TwentyDescentSwan.lean)
proves the algebraic descent criterion below.
[TwentyDescentCoefficient.lean](../../LocalPerfectoid/TwentyDescentCoefficient.lean)
proves the coefficient calculation and the return of equivariant tuple
values from an auxiliary integral extension to the Swan ring.
[TwentyDescentCover.lean](../../LocalPerfectoid/TwentyDescentCover.lean)
constructs the bounded evaluation map given a cover, a compatible tuple
algebra and an evaluation into that extension.
[TwentyDescent.lean](../../LocalPerfectoid/TwentyDescent.lean) proves
descent of Frobenius on integral lattices and the conclusion from the
resulting presentations. The existence of the cover and construction
of the auxiliary rings from it are mathematical arguments. In particular the general
approximation theorem in §3 of the research argument remains an input
requiring review.

## The reduction

Let $A$ be a perfectoid Tate ring at $p$ and put $S=A^\circ$. Let $B$ be
**any integral Swan-seminormal $A$-algebra**. Give it the topology defined
by powers of a pseudouniformizer on the integral closure $T$ of $S$ in $B$.
Fix a pseudouniformizer $v$ with compatible $p$-power roots and $v^p\mid p$
in $S$.

For each $b\in T$ choose a monic equation $F(b)=0$ over $S$. Suppose
there is a perfectoid Tate ring $P$ over $A$ with a finite group $G$
of continuous $A$-automorphisms such that

* $A=P^G$ and $S=A\cap P^\circ$, with $v$ a pseudouniformizer in $P$.
* In $P[Z]$ we have $F=\prod_{i\in\Omega}(Z-x_i)$, for a finite $G$-set
  $\Omega$, with $g x_i=x_{gi}$.
* $P^\circ$ has the [one-equation approximation property](Problem20Lattice.md).

**Claim.** Under these hypotheses the uniform completion of $B$ is
perfectoid. The cover and its group may vary with $b$. There is no bound
on the degrees or on the $p$-parts of the group orders.

The first two conditions are exactly the ordered splitting construction
of [§5 of the research argument](Problem20.md) applied to a single
equation. Only $P^G=A$ is needed. In that construction the equality of
unit balls follows from surjectivity on rank-one points. One can also
use any other cover satisfying the hypotheses. The third condition is
the remaining general analytic input when using these covers.

## 1. An algebraic criterion for descent

Suppose $B\hookrightarrow R$ is integral and $R$ is reduced. For a prime
$q$ of $B$ say that $y\in R$ has a scalar value on the reduced fibre if
$$
                s y-a\in\sqrt{qR}
       \quad\text{for some }s\in B\setminus q,\ a\in B.
$$
Equivalently the image of $y$ in $(R\otimes_B\kappa(q))_{\rm red}$ is
a scalar. Indeed, after expressing the scalar as a fraction, clear a
denominator outside $q$ in the vanishing of a power. Multiplying both
$s$ and $a$ by this denominator gives the displayed condition.

**Criterion.** If $y$ has a scalar value at every prime and $B$ is
Swan-seminormal, then $y\in B$.

This is `ScottishTwenty.Descent.integral_descent`. Here is the proof.
Replace $R$ by $B[y]$. The condition passes to this subalgebra by lying
over, and all its elements have scalar values by addition and multiplication.
Now $R$ is module-finite over $B$. Let $D$ be the largest $R$-ideal
contained in $B$. If $D\ne B$, choose a minimal prime $q$ over $D$ in
$B$. For $x\in R$ put $z=sx-a$ as in the condition. Localizing at
$B\setminus q$ gives $qB_q=\sqrt{DB_q}$, hence
$z\in\sqrt{DR_q}$. Thus $tz^n\in D$ for some $t\notin q$ and some $n$.
All sufficiently large powers of $tz$ belong to $D$. Swan's square-cube
condition and reducedness of $R$ imply $tz\in B$ by descending the
exponents, so $tsx\in B$. Do this for each member of a finite module
generating set of $R$. The product of the resulting $ts$ belongs to $D$
and lies outside $q$, a contradiction.

## 2. Evaluating invariant tuples

All $x_i$ are in $P^\circ$ by integrality. Define a $P$-subalgebra of
$P^\Omega$ by
$$
 C=\{(y_i)\mid y_i-y_j\in\sqrt{(x_i-x_j)P}\text{ for all }i,j\}.
$$
It contains the diagonal and $x$. It is closed under extraction of elements
whose squares and cubes belong to $C$, since equal squares and cubes
give equal elements in every reduced ring. It is stable for the action
$(g y)_i=g(y_{g^{-1}i})$. Let $C^+=C\cap(P^\circ)^\Omega$, the integral
closure of $P^\circ$ in $C$ by `ScottishTwenty.Split.mem_plus`.

Write $E=B\otimes_A P$ and form
$$
       R=\prod_{i\in\Omega} E/\sqrt{(b\otimes 1-1\otimes x_i)E}.
$$
Every element of $P$ satisfies its monic orbit polynomial over $A$,
so $R$ is integral over $B$. The map $B\to R$ is injective. Indeed,
for every prime $q$ of $B$ the map $A\to\overline{\kappa(q)}$ extends
to $P$ by lying over and algebraicity. Some $x_i$ maps to the value of
$b$ because $F(b)=0$. This gives a map out of the corresponding factor
of $R$ extending the given map on $B$. Reducedness of $B$ proves injectivity.
We can ignore the zero-ring case throughout.

For $y\in C^G$ let $Y\in R$ have $i$-th component the image of $y_i$.
We show $Y\in B$ by the criterion. This can be done using two polynomials
with invariant coefficients, without any transitivity assumption on the
labels. Form
$$
       H(U,X)=\prod_i\big(b-x_i+U(X+y_i)\big).
$$
Here $b$ is first a formal variable. The coefficients in $P$ are invariant
and therefore in $A$. Substitute the actual $b$ to get $H\in B[U,X]$.

Fix $q$ and write $k=\kappa(q)$. The multiplicity $r\ge1$ of $b$ as a
root of $F$ over $k$ satisfies
$$
       c=[U^r]F(b+U)\ne0.
$$
At any geometric point of the fibre of $R$ one of the factors indexed
by $i$ supplies the point, with $x_i=b$ and $Y=y_i$. Exactly $r$ labels
have value $b$ there. All their $y_j$ have the same value $Y$, by the
ordinary radical conditions defining $C$. Consequently
$$
                   [U^r]H(U,X)=c(X+Y)^r.
$$
The left side and $c$ are independent of the geometric point. In
characteristic zero the coefficient of $X^{r-1}$ determines $Y$ in $k$.
In characteristic $p$ write $r=p^e m$ with $p\nmid m$. Then the
coefficient of $X^{r-p^e}$ is $cmY^{p^e}$. The field $k$ is perfect.
Indeed Frobenius on $S/pS$ is surjective, so every characteristic-$p$
residue field of $A=S[1/v]$ is perfect. The extension to a residue field
of $B$ is algebraic. All other residue fields have characteristic zero
because integers prime to $p$ are units in $S$. Thus $Y$ again has
one value in $k$. Testing all geometric points proves the scalar
condition in the reduced fibre.

The criterion now gives a ring map $C^G\to B$ by uniqueness in $R$.
It sends $x$ to $b$ and the diagonal $A$ to its given image. For
$y\in(C^+)^G$, the coefficients of $\prod_i(Z-y_i)$ are in
$P^\circ\cap A=S$, and this polynomial kills $Y$ in $R$. We have obtained
a map
$$
                     f:(C^+)^G\longrightarrow T
                     \quad\text{with }f(x)=b .
$$
The theorem `ScottishTwenty.Descent.descend_equivariant` uses the map
$e:P^\Omega\to R$ whose $i$-th component takes the image of the $i$-th
coordinate. It proves that $e(y)$ comes from $B$. The proof applies the
coefficient formula modulo every prime containing $qR$. At primes where
the multiplicity increases, both sides of the formula at degree $r$
vanish. The theorem `ScottishTwenty.Descent.presentation_of_cover` then
constructs $f$ using integrality of $S\to P^\circ$, which follows in
this setup by applying the orbit polynomial to bounded elements.

The collision test used all algebraic primes. No passage from continuous
valuations to algebraic primes is needed in this evaluation.

## 3. Descent at a precision independent of the cover

By [the split argument](Problem20Split.md), Frobenius is surjective
modulo $v^p$ on $C^+$. We give the details of why this persists on
$(C^+)^G$. Set $k=v_p(|G|)$, $N=p^{k+1}$ and let $u^N=v$ be the fixed
root coming from $S$. Write $t=u^p$.

Given an invariant $a\in C^+$, take $z\in C^+$ with $z^N\equiv a$
modulo $v^p=t^N$. For each $g$ we get $(gz-z)^N\in t^NC^+$ by the
binomial formula since $v^p\mid p$. Integral closedness of $C^+$ in
$C$ and invertibility of $t$ in $C$ imply $gz-z\in tC^+$.
The elementary symmetric polynomial of degree $p^k$ in $(gz)_{g\in G}$
is invariant and is congruent to $\binom{|G|}{p^k}z^{p^k}$ modulo $t$.
The integer coefficient is prime to $p$ by Lucas's theorem. Multiplying
by an inverse modulo $p$ gives invariant $w$ with $w^p\equiv a$
modulo $t$. Division of an invariant difference by $t$ stays invariant
by cancellation. Iterate on the error divided by $u^p$, using weights
$1,u,\ldots,u^{N-1}$, to obtain a root modulo $v^p$. The cross terms
are multiples of $p$.

This is `ScottishTwenty.Descent.fixed_uniform_precision`. Applying $f$
gives the desired root of $b$ modulo $v^pT$. Since this holds for every
$b$, the uniform completion is perfectoid by
`ScottishTwenty.Descent.perfectoid_of_presentations`. In particular there
is no need to identify that completion with a second perfectoidization
or to treat a quotient by arbitrary relations separately.

**Scope of the reduction.** The hypotheses about the splitting ring and
the one-equation approximation property remain visible. The Lean result assumes the cover data,
the action on bounded tuples, the auxiliary extension $R$ with $e$, and
perfection of the residue fields of $B$. Constructing these inputs from
the starting hypotheses remains to be formalized. The conclusion concerns the specified uniform topology.
