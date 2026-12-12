# Problem 11. A rigid open immersion after scalar extension

**Historical draft.** See [the proof matching the Lean formalisation](../Problem11Lean.md) for the revised choice of functions and the classical atlas conventions.

**Proposed answer.** No, in the classical Tate category. Over $\mathbf Q_p$ we construct an admissible open in the closed bidisc whose defining affinoid cover fails the admissibility test on a new disc after a change of ground field. Both spaces are separated.

## Which notion of admissibility is used?

For a classical rigid affinoid $X$, an affinoid subdomain cover of a subset $U$ of its classical points exhibits $U$ as an admissible open if every morphism $V\to X$ from an affinoid over the same field with classical image in $U$ has image covered by finitely many members. The cover is then admissible. See [Conrad, *Several approaches to non-archimedean geometry*, Definition 2.2.6](https://archive.math.arizona.edu/swc/aws/2007/ConradNotes11Mar.pdf#page=14).

Scalar extension of a separated rigid space is constructed by gluing the scalar extensions of its affinoid charts along the extended intersections. Those charts constitute an admissible cover of the extended source. The issue in this problem is whether their images give the same admissible open structure in the extended target. See [Conrad, *Irreducible components of rigid spaces*, §3.1](https://math.stanford.edu/~conrad/papers/irredpaper.pdf#page=18).

## Construction

Take $k=\mathbf Q_p$ and $0<r<1$ outside $p^{\mathbf Q}$. Choose nested closed intervals $[a_n,b_n]$ in $(0,1)$ with endpoints in $p^{\mathbf Q}$ and intersection $\{r\}$, indexed by $n\ge1$. Let

$$
 X=\operatorname{Sp} k\langle Y,Z\rangle,\qquad
 P_n(Z)=Z^{p^{n!}}-Z.
$$

The polynomials $P_n$ divide $P_{n+1}$ over $\mathbf Z$, because $p^{n!}-1$ divides $p^{(n+1)!}-1$. Hence their absolute values are nonincreasing on the closed unit disc. Define

$$
 U_n=\{a_n\le |Y|\le b_n,\quad |P_n(Z)|^n\le |p|\},\qquad
 U=\bigcup_{n\ge1}U_n.
$$

Each $U_n$ is a strict Laurent subdomain after clearing denominators in the two radius inequalities. All pairwise intersections are again Laurent subdomains.

## The affinoid test over the original field

Let $V\to X$ be any morphism from a strict $k$-affinoid with classical image in $U$. Use $Y,Z,P_n$ also for the pulled-back functions. Suppose there is no finite subcover of the image. Choose a classical point $x_N$ of $V$ outside the inverse images of $U_1,\ldots,U_N$. Its image belongs to some $U_j$ with $j>N$, so

$$
 a_N\le|Y(x_N)|\le b_N,\qquad
 |P_N(Z(x_N))|>|p|^{1/N}.
$$

Thus $|Y(x_N)|\to r$ and $|P_i(Z(x_N))|\to1$ for every fixed $i$.

Let $R=\mathcal O(V)$ with supremum seminorm $\|\cdot\|$ on classical points. We use three standard facts for strict affinoids. A function attains its supremum at a classical point. A nonzero supremum has a positive integral power in $|k^\times|$, by finiteness of the residue field extension of a classical point. The canonical reduction

$$
 \widetilde R=\{g\in R:\|g\|\le1\}/\{g\in R:\|g\|<1\}
$$

is a reduced finitely generated algebra over the residue field, hence noetherian. Reducedness also follows directly from power multiplicativity of the supremum seminorm. Nilpotents in $R$ cause no problem. For finite generation see [Temkin, *Introduction to Berkovich analytic spaces*, Fact 3.4.1.1 and Exercise 3.4.1.2](https://arxiv.org/pdf/1010.2235#page=19). For the maximum modulus argument in the affinoid admissibility test see [Conrad, *Several approaches to non-archimedean geometry*, Example 2.2.8](https://archive.math.arizona.edu/swc/aws/2007/ConradNotes11Mar.pdf#page=15).

Divisibility gives an increasing chain of ideals $\operatorname{Ann}_{\widetilde R}(\overline{P_n})$. Let $L$ be a stabilisation index, $B=P_L$ and $I=\operatorname{Ann}_{\widetilde R}(\bar B)$. Lift a finite set of generators of $I$ to $h_1,\dots,h_m$ of norm at most one. Each $\|h_i B\|<1$. Choose a positive integer $D$ such that $\|h_iB\|^D<r$ for every $i$.

Set $s=\|B^D Y\|$. The sequence $x_N$ shows that $s\ge r$. Since $s\in p^{\mathbf Q}$ and $r\notin p^{\mathbf Q}$, in fact $s>r$. Choose $e\ge1$ and $c\in k^\times$ with $s^e=|c|$. The element

$$
 A=\frac{(B^D Y)^e}{c}
$$

has norm one. We will show that its nonzero reduction both belongs to and annihilates $I$.

1. For each $i$,
   $$
   \|A h_i^{De}\|
      =\frac{\|((B h_i)^D Y)^e\|}{s^e}
      \le \left(\frac{\|B h_i\|^D}{s}\right)^e<1 .
   $$
   Thus $\bar A\bar h_i^{De}=0$. Raising $\bar A\bar h_i$ to the power $De$ shows that it too vanishes by reducedness. Hence $\bar A I=0$.
2. Choose $M\ge L$ so large that $b_n<s$ for $n>M$. Every classical point with $|A|=1$ has $|Y|\ge s$, since $|B|\le1$. It belongs to some $U_n$ with $n\le M$, so $|P_M|\le |P_n|<1$ there. At all other points $|A|<1$. Hence $|AP_M|<1$ everywhere, and the maximum modulus principle gives $\|AP_M\|<1$. This means $\bar A\in\operatorname{Ann}(\overline{P_M})=I$.

Now $\bar A^2=0$, contradicting $\bar A\ne0$ and reducedness. This proves the required finiteness for every $V$. Consequently $U\hookrightarrow X$ is an open immersion with admissible affinoid cover $(U_n)$. The source is separated since it is an open subspace of a separated space.

## The new disc after extension

Take $k'$ to be the completion of $k(y)$ with the radius-$r$ Gauss absolute value and $y$ an indeterminate. Distinct nonzero monomials of a polynomial in $y$ have distinct absolute values since $r\notin p^{\mathbf Q}$. In a rational function of absolute value one the two dominant monomials must have equal degree, so the residue is the quotient of their coefficients modulo the maximal ideal, after a common scaling. Thus the residue field of $k(y)$ is $\mathbf F_p$. Completion preserves it. Every finite extension of $k'$ has finite residue field.

In $X_{k'}$ consider the affinoid disc $D=\{Y=y\}$. Every classical point of $D$ belongs to some $(U_n)_{k'}$. Indeed its $Z$-coordinate lies in the valuation ring of a finite extension, so $|P_i(Z)|<1$ once $i!$ is a multiple of the residue degree. As $|P_n(Z)|\le |P_i(Z)|$ for $n\ge i$, the inequality $|P_n(Z)|^n\le|p|$ follows for all sufficiently large $n$. The radius conditions hold automatically.

Yet no finite number of these charts covers the disc. Given $N$, choose a root $z$ of $P_N(T)-1$ in a finite extension of $k'$. This root has $|z|\le1$ by monicity and integrality of the coefficients. Then $|P_i(z)|=1$ for all $1\le i\le N$ by divisibility and $P_N(z)=1$. Thus $(y,z)$ escapes the first $N$ charts.

If the scalar extension of $U\hookrightarrow X$ were an open immersion, the admissible affinoid cover of $U_{k'}$ by its extended charts would identify with an admissible cover of its image. The morphism $D\to X_{k'}$ has classical image in that image, so the affinoid test would give a finite subcover. This is a contradiction.

The argument concerns admissibility in the classical rigid category. In the adic or Berkovich category the new disc has additional points, and the same classical covering argument does not apply.
