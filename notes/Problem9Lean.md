# Problem 9. A finite étale counterexample

**Answer.** Stable uniformity can fail after a finite étale morphism of complete Hausdorff Huber pairs. We take the whole ring as the ring of integral elements on both sides. The map is complexification of a real algebra, with a principal adic topology. The fields of constants carry the discrete topology. This answers [Kedlaya's Problem 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_9) as stated. The example has nonanalytic points and leaves the Tate case open.

The key is to separate two conjugate divisors. Over the real algebra, inverting a denominator that vanishes on one forces inversion of the other. Over the complex algebra we can invert one alone. A square-zero ideal detects the difference.

## 1. A module with one bad denominator

Put $S_0=\mathbf C[X,Y]$ and $R_0=\mathbf R[u,v]$. Map $R_0$ to $S_0$ by
$$
 u\longmapsto X+Y,\qquad v\longmapsto i(X-Y).
$$
Complex conjugation on coefficients combined with the interchange of $X$ and $Y$ fixes the image. In particular $X\mid a$ implies $Y\mid a$ for every $a$ in this image. Take the $S_0$-module
$$
 M=(S_0)_{(X)}/(S_0)_{(X,Y)}.
$$
Multiplication by $X$ on $M$ is injective. Indeed, if $Xw$ belongs to the smaller local ring, its numerator there is divisible by $X$, so we can cancel. Multiplication by $X$ misses the class of $1/Y$. Reduction modulo $X$ identifies
$$
 M/XM=\mathbf C(Y)/\mathbf C[Y]_{(Y)}.
$$
In particular each class in this cokernel is killed by some power of $Y$.

**The real denominators.** For each $a\in R_0$ the map $M\to M[1/a]$ is surjective. For $a=0$ the target is zero. If $X\nmid a$ then $a$ acts surjectively on $M$, since it is a unit of the larger local ring. Otherwise write $a=X^r b$ with $r\ge 1$ and $X\nmid b$. We have $Y\mid b$, so $Y$ is invertible after localising at $b$. The cokernel computation implies that $X$ acts surjectively on $M[1/b]$. Thus $M\to M[1/b]\to M[1/a]$ is a composite of surjections.

## 2. An unbounded sequence of finite blocks

Adjoin a parameter $\pi$, put $R=R_0[\pi]$, $S=S_0[\pi]$, and use the $S$-module
$$
 N=\bigoplus_{j\ge 1} M[\pi]/\pi^j M[\pi].
$$
For $a\in R$, the map $N\to N[1/a]$ is still surjective. On a block of length $j$, the actions of $a$ and $a(0)$ differ by a commuting nilpotent. Localising at either therefore gives the same module. Apply the result for $M$ coefficientwise and take the direct sum.

In contrast, $X$ is injective on $N/\pi^q N$ for every $q$. For each $d\ge 0$ the constant term $m=[1/Y]$ in the block of length $d+1$ satisfies
$$
 \pi^d m\notin XN+\pi^{d+1}N. \tag{1}
$$
Read off the coefficient of $\pi^d$ in that block. The use of arbitrarily long blocks is essential to this obstruction.

## 3. Uniformity on every chart of the source

Give the trivial square-zero extension $A=R\ltimes N$ the $\pi$-adic topology, using $(\pi,0)$ as parameter. For a finite set $T\subset A$ generating an open ideal and $s\in A$ write
$$
 J=A[1/s],\qquad D=A[T/s]\subseteq J.
$$
The completed chart is uniform if and only if there is a single $n\ge 0$ with
$$
 z\in J,\quad \exists d\ge 0\ \forall k\ge 0,\ \pi^d z^k\in D
 \quad\Longrightarrow\quad \pi^n z\in D. \tag{2}
$$
Indeed the neighbourhoods $\pi^j D$ give the rational localisation topology. A subset $E$ is bounded precisely when $\pi^d E\subseteq D$ for some $d$. Apply this first to the powers and then to the set of all power-bounded elements. Uniformity is equivalent before and after separated completion. [NineChart](../LocalPerfectoid/Shared/NineChart.lean) checks this step without assuming that $\pi$ is a unit.

Project to $R$, writing bars for images. In $\bar J=R[1/\bar s]$ the corresponding model $\bar D=R[\bar T/\bar s]$ is a finite type algebra over a field. For $\bar s=0$ the bound is automatic. Otherwise its integral closure $C$ in $\bar J$ is a finite $\bar D$-module by finiteness of normalisation. Each element satisfying the premise of (2) is almost integral over $\bar D$, hence integral since $\bar D$ is noetherian. The ascending chain
$$
 \{c\in C:\pi^j c\in\bar D\}\qquad(j=0,1,\ldots)
$$
stabilises. Each element under consideration occurs in some member by taking $k=1$, so the stabilising index gives a common bound.

The kernel of $J\to\bar J$ is $N[1/\bar s]$. It lies in $D$ since every element comes from $N$. As $D$ maps onto $\bar D$, it is the entire inverse image of $\bar D$. The same bound works in $J$, proving stable uniformity of $A$.

## 4. One failed chart after complexification

Put $B=A\otimes_{\mathbf R}\mathbf C$, again with the $\pi$-adic topology. This is finite free of rank two and étale over $A$. The action of $S$ on $N$ gives a homomorphism $B\to S\ltimes N$ extending $(r,n)\mapsto (r,n)$ with the indicated substitution on $r$. Choose $s=(u-iv)/2$ in $B$. Its image is $(X,0)$. The chart with model $B[\pi/s]$ is rational since $(\pi)$ is open.

Suppose that (2) holds for this chart with exponent $d$. For each $w\in B$ with $w^2=0$, the fraction $z=w/s^{d+2}$ is power-bounded. Indeed $\pi^{d+2}z$ belongs to the model and $z^2=0$. Thus $\pi^d z$ belongs to the model. Write it as $b/s^k$ with $b\in(s,\pi)^k$. Clearing denominators in $B$ introduces a possible extra factor $s^r$, giving
$$
 s^{r+k}\pi^d w=s^{r+d+2}b \in (s^{r+k+1},\pi^{d+1}).
$$
For the inclusion, terms with at most $d$ factors of $\pi$ have enough factors of $s$, and the rest are divisible by $\pi^{d+1}$.

Take $m$ as in (1) and let $w$ be the image of $(0,m)$ in $B$. Map this inclusion to $S\ltimes N$ and read the second component. With $\ell=r+k$ this gives
$$
 X^\ell \pi^d m\in X^{\ell+1} N+\pi^{d+1}N.
$$
Cancelling $X^\ell$ modulo $\pi^{d+1}N$ contradicts (1). Thus this completed rational localisation fails uniformity.

## 5. The complete pairs and the Lean statement

Take separated completions of $A$ and $B$. The finite free extension completes by base change, with the finite module topology, so it remains finite étale. The whole plus ring on the target is integral over the whole plus ring on the source. The adic spectra and their rational section rings are preserved by completion. In particular stable uniformity still holds downstairs and fails upstairs. This last step is proved in [NineComplete](../LocalPerfectoid/Questions/Q09/NineComplete.lean).

The proposition in [NineQuestion](../LocalPerfectoid/Shared/NineQuestion.lean) quantifies over all Huber pairs and finite étale maps. It compares uniformity of rational sections with the completed-chart condition. [NineMain](../LocalPerfectoid/Questions/Q09/NineMain.lean) proves both the complete counterexample and the negation of the original universal statement. The [audit](../Audit.lean) checks this exact type and the transitive axioms.
