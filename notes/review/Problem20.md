# Problem 20. Uniform completion after Swan seminormalization

**Verified result.** [SwanGeneral.lean](../../LocalPerfectoid/Questions/Q20/SwanGeneral.lean) proves the general uniform completion theorem with arbitrary $p$-torsion. [Section 43](#43-the-unconditional-lean-theorem) gives the route through the proof, including the [finite étale theorem](../Problem20Etale.md). The [characteristic-$p$ proof](../Problem20CharP.md) is shorter in that case.

The earlier approaches below are retained for their separate intermediate results. Statements of outstanding work in their discussions describe those approaches at the time of writing.

**Earlier ordered-root argument for review.** The [cyclotomic construction](../Problem20Fourier.md) gives the required instance of Lemma 1. The [weighted trace and limit proof](../Problem20Integral.md) gives Lemma 2 with explicit uniform exponents, without invoking almost purity. [Applications.lean](../../LocalPerfectoid/Questions/Q20/Applications.lean) proves the perfectoid quotient assertion in Proposition 3, the ideal lattice result, Lemma 5 and the uniform-completion theorem for elementwise split equations. [Finite-group descent](../Problem20Integral.md#descent-from-a-perfectoid-ring-with-a-finite-group-action) gives the conclusion for equations split by a perfectoid ring with topological fixed ring $A$. The existence of the general ordered-root cover in Section 5 remains unverified. The topology on an infinite seminormalization requires some care. The statement below specifies the uniform topology intrinsically. It does not assert anything about the ordinary completion for an independently chosen, possibly nonuniform topology.

Let $A$ be a perfectoid Tate ring at the prime $p$, let $C$ be a module-finite commutative $A$-algebra and let $B=C^{\mathrm{sn}}$ be its seminormalization in the sense of Swan. Fix a topologically nilpotent unit $\pi$ of $A$ with $\pi^p\mid p$ in $A^\circ$. As usual, after replacing it by a unit multiple in $A^\circ$, take $\pi$ to have compatible $p$-power roots. Write
$$
 B^+ = \text{integral closure of }A^\circ\text{ in }B,\qquad
 B^{\widehat u}=\widehat{B^+}_{\,\pi}[1/\pi].
$$

**Theorem.** $B^{\widehat u}$ is perfectoid.

This is the usual uniform completion. Indeed, $B$ is integral over $A$, so $B=B^+[1/\pi]$ by clearing denominators in monic equations. For every map to a complete uniform Tate ring extending a continuous map on $A$, $B^+$ maps into the power-bounded elements by integral closedness. The displayed completion has the universal property of uniform completion. Its uniformity also follows from the more precise identification in the proof below. Equivalently one can use bounded multiplicative seminorms extending those of $A$, normalized at $\pi$. This interpretation does not require $B$ to be finite over $A$.

The proof has two parts. We first show that closed radicals of ideals in a perfectoid Tate ring can be computed by taking the closure of the ordinary radical. We then use the ordered roots of a polynomial to construct enough honest subintegral elements before passage to the uniform completion. In particular, identifying an integral perfectoidization alone would leave a gap.

## 1. Characteristic $p$

Here there is an independent short proof. The ring $A$ is perfect, so every residue field of $A$ is perfect. All residue fields of $C$ are finite extensions of such fields and hence perfect. Thus $C\to C^{\mathrm{perf}}$ is integral, bijective on spectra and induces isomorphisms on all residue fields. The target is perfect and hence seminormal. Consequently $C^{\mathrm{sn}}=C^{\mathrm{perf}}$. One may also argue by observing that $C^{\mathrm{sn}}$ has the same perfect residue fields and its own perfection is a reduced subintegral extension, hence trivial. This uses the residue fields of **all** primes.

The integral closure $B^+$ is perfect, since any $p$-th root in $B$ of an element integral over $A^\circ$ is again integral. Frobenius and its inverse extend to the completion (the filtrations $\pi^n$ and $\pi^{pn}$ are cofinal). A complete perfect Tate ring of characteristic $p$ is perfectoid. This also handles ordinary completion for a topology in which both Frobenius and its inverse are continuous.

## 2. A quantitative Fourier input

Write $H=\mathbf Z[1/p]/\mathbf Z$, $H_s=p^{-s}\mathbf Z/\mathbf Z$ and $E=\widehat{\mathbf Q_p(\mu_{p^\infty})}$. Use $v(p)=1$, $|p|=p^{-1}$. For $a\in E[H_s]$ write
$$
 \|a\|_c=\max_{t\in H_s}|a_t|,\qquad
 M(a)=\max_{\chi:H_s\to\mu_{p^s}} \left|\sum_t a_t\chi(t)\right|.
$$
The inclusions $E[H_s]\to E[H_{s+1}]$ preserve both norms. The completion in coefficient norm is $c_0(H,E)$ with convolution.

**Lemma 1.** Fix $0<b<1/(p-1)$. There exist $d\ge 2$, $s_j\to\infty$, and $a_j\in \mathbf Q_p(\mu_{p^\infty})[H_{s_j}]$, Cauchy in coefficient norm, such that
$$
 \|a_j-(\delta_{1/p}-1)\|_c\le p^{-b},
 \qquad p^{s_j} M(a_j)^d \longrightarrow 0.
 \tag{1}
$$

**Proof.** Use [Fresnel and de Mathan, *Algèbres $L^1$ p-adiques*, Bull. Soc. Math. France **106** (1978), 225–260](https://www.numdam.org/item/BSMF_1978__106__225_0/), especially Theorem 3, the proof of Theorem 2, and pp. 249–250 in the proof of Theorem 6(b). The coefficient-norm quotient by the Fourier kernel is isometric to the Fourier image for a complete coefficient field containing all the $p$-power roots of unity. The Fourier norm of $\delta_{1/p}-1$ is $p^{-1/(p-1)}$. Hence it is within distance strictly less than $p^{-b}$ of some kernel element. In the notation of [printed pp. 249–250](https://www.numdam.org/article/BSMF_1978__106__225_0.pdf#page=26) the union of the $M_d$ is dense in the kernel. These are precisely limits of elements supported at levels $s_j$ with $p^{s_j}M(a_j)^d\to 0$ for one fixed $d$. The condition on p. 250 is written there as $\|\widehat{a_j}\|p^{s_j/d}\to0$. This last estimate, stronger than density of nilpotents, is important. Apply it within the same open ball, discard initial terms, then approximate the finitely many coefficients of each $a_j$ by algebraic cyclotomic coefficients with error $\le p^{-2s_j}$. This leaves (1) intact. The cyclotomic coefficient level can greatly exceed $s_j$.

For any $d$ independently chosen transforms $a_j^{(1)},\ldots,a_j^{(d)}$ obtained by Galois conjugation of coefficients and multiplication by characters of $H_{s_j}$, finite Fourier inversion gives
$$
 \big\|a_j^{(1)}\cdots a_j^{(d)}\big\|_c
 \le p^{s_j}\prod_{\ell=1}^d M(a_j^{(\ell)})
 = p^{s_j}M(a_j)^d.
 \tag{2}
$$
Indeed conjugation permutes the characters up to conjugating the values, and the only denominator is the order of $H_{s_j}$. In particular there is no dependence on the coefficient field degree. $\square$

## 3. An algebraic approximation lemma

The proof below records the original approach. The [formal proof](../Problem20Integral.md) instead tracks explicit principal quotients in a compatible pair of towers. Its exponents in Lemma 2 are $d=p^5(p^3+3)+p^3+1$ and $k=4$.

Call an integral perfectoid ring simply integral perfectoid here, to distinguish it from a Tate ring.

**Lemma 2.** There are integers $d,k>0$, depending only on $p$, with the following property. In any integral perfectoid ring $S$, if $x,z\in S$ and $f=x^p+pz$, there is $h\in S$ with
$$
                  h^d\in fS,\qquad (h-x)^{p^k}\in pS.
 \tag{3}
$$

**Preliminaries.** By [Česnavičius–Scholze, *Purity for flat cohomology*, Prop. 2.1.12](https://arxiv.org/abs/1912.10932), we may lift $x,z$ to a $p$-torsion-free integral perfectoid ring surjecting onto $S$, defining $f$ upstairs by the same formula. We can also assume that $fS$ is $p$-adically closed and $p$-saturated. In fact replace $S$ by $S\langle X^{1/p^\infty}\rangle$, completed $p$-adically, and replace $f$ by $f+X$ and $x$ by $x+X^{1/p}$. The new difference is a multiple of $p$, and we specialize $X^{1/p^n}\mapsto0$ at the end. Multiplication by $f+X$ is injective modulo $p^r$ for every $r>0$, by looking at the largest exponent in a finite polynomial. Consequently, if $(f+X)b_j$ is Cauchy, so is $b_j$, which proves closedness by completeness. If $py=(f+X)b$, reduction modulo $p$ shows that $b$ is divisible by $p$. Cancellation of $p$ gives saturation. After this replacement, writing $S,f$ again for the auxiliary ring and its modified element, we have $fS[1/p]\cap S=fS$. Thus $fS[1/p]$ is closed in $S[1/p]$, since it has closed intersection with the open lattice $S$. This auxiliary ring is integral perfectoid by Prop. 2.1.11(a) of the same paper.

Choose $\omega\in S$ a unit multiple of $p$ with compatible $p$-power roots, as in §2.1.2 of that paper. Write $R=S[1/p]$, a perfectoid Tate $\mathbf Q_p$-algebra endowed with its spectral norm. Then $S\subset R^\circ$ and $\omega^\delta R^\circ\subset S$ for every positive $\delta\in\mathbf Z[1/p]$. For the latter inclusion, take $t=\omega^{1/p}$. Suppose $z^p\in S$ with $z\in S[1/p]$, and let $m\ge0$ be minimal with $t^m z\in S$. If $m>0$, then $(t^m z)^p\in t^p S$, so injectivity of Frobenius $S/tS\to S/t^p S$ forces $t^m z\in tS$, contradicting minimality. Thus $S$ is closed under $p$-th roots in $S[1/p]$. For a power-bounded $w$, its powers lie in a fixed $p^{-N}S$, so $(\omega^\delta w)^{p^r}\in S$ for large $r$. Iterating root closure proves the inclusion. The notation for spectral norms below uses the normalization $\|\omega^\delta\|=p^{-\delta}$, valid pointwise since $\omega/p$ is a unit of $S$.

Choose $a=1/p$, $\lambda=\omega^a$ and $u=1+\lambda f$, a unit in $S$. Choose $1/p<b<1/(p-1)$ in Lemma 1. In $R$ form the tower of **full** finite étale algebras
$$
 R_0=R,\quad
 R_n=R[Z_n,U_n]/(\Phi_{p^n}(Z_n),\,U_n^{p^n}-u)\quad(n\ge1)
$$
with both variables sent to the $p$-th powers of the next ones. This uses all primitive roots and all choices of the Kummer root, even when some of them already belong to $R$. At level $n$, $R_n/R$ is a torsor for the group acting by $Z_n\mapsto Z_n^r,\ U_n\mapsto Z_n^t U_n$, where $r\in(\mathbf Z/p^n)^\times,\ t\in\mathbf Z/p^n$; this follows on geometric fibres. The tower maps are finite étale and faithfully flat as well. All $R_n$ are perfectoid. Their spectral norms are compatible since the maps on spectra are surjective. Both $U_n$ and $U_n^{-1}$ have norm at most one.

**Compatible bounded traces.** Fix $0<\epsilon<(1-a)/p$. Choose elements $v_n\in R_n$ with
$$
    \mathrm{Tr}_{R_n/R_{n-1}} v_n=1,\qquad
    \|v_n\|\le p^{\epsilon_n},\qquad
    \epsilon_n\in\mathbf Z[1/p]_{>0},\quad\sum_n\epsilon_n<\epsilon .
 \tag{4}
$$
Here is a justification of the trace bound. For a step $D/F$ of constant rank $e$, finite étale almost purity gives almost finite projectivity of $D^\circ$ over $F^\circ$ and almost perfection of the trace pairing, with respect to the ideal generated by $\omega^\eta$, $\eta>0$ in $\mathbf Z[1/p]$. See [Kedlaya–Liu, *Relative p-adic Hodge theory I*, Thm. 3.6.21, Def. 5.5.8 and Thm. 5.5.9](https://arxiv.org/abs/1301.0792). The units $\omega^{-\eta}$ give the required norms arbitrarily close to one from above, with reciprocal inverse norms. The almost trace pairing agrees with the ordinary trace pairing after inverting $p$. Ordinary traces carry $D^\circ$ into $F^\circ$ by the geometric fiber formula, and both lattices are $p$-torsion-free. Thus this pairing on the lattices induces the almost trace pairing. Let $I=\mathrm{Tr}_{D/F}(D^\circ)\subset F^\circ$. Factor $\omega^\eta\mathrm{id}_{D^\circ}$ through a finite free module, evaluate at 1, and multiply by another $\omega^\eta$ to express the resulting functionals as traces. This gives $\omega^{2\eta}\in I D^\circ$. Taking the norm polynomial of an expression $\omega^{2\eta}=\sum_i c_i w_i$ with $c_i\in I,\ w_i\in D^\circ$ gives $\omega^{2e\eta}\in I^e$. Indeed the polynomial $\mathrm N_{D/F}(\sum_i X_i w_i)$ is homogeneous of degree $e$ with coefficients in $F^\circ$, as one sees pointwise by splitting the étale algebra. Taking $\eta$ small proves (4).

Put $w_n=\prod_{i=1}^n v_i$ and $T_n(y)=\mathrm{Tr}_{R_n/R}(w_n y)$. These $R$-linear maps fix $R$, agree on overlaps by transitivity, and have operator norm at most $p^\epsilon$ by the sum-over-the-group formula. They therefore define a bounded projector on the completion of the union.

**The projected approximants.** Choose a strictly increasing sequence $N_j\ge s_j$ so the coefficients of $a_j$ lie in $\mathbf Q_p(\mu_{p^{N_j}})$. Use compatible embeddings into $R_{N_j}$ sending the chosen member of a compatible sequence of primitive roots to $Z_{N_j}$. With $0\le m<p^{s_j}$, form
$$
 Y_j=\sum_m(a_j)_{m/p^{s_j}} U_{s_j}^m,\qquad
 h_j=\lambda^{-1/p} T_{N_j}(Y_j).
$$
The $Y_j$ are Cauchy because the representative exponents are always in $[0,1)$ and the maps from the coefficient normed spaces are contractions compatible with increasing the level. Thus $h_j$ tends to some $h\in R$. By (1),
$$
 \|Y_j-(U_1-1)\|\le p^{-b},\qquad
 \|(U_1-1)-\lambda^{1/p}x\|\le p^{-1/p}.
$$
For the second inequality take the $p$-th power and reduce modulo $p R_1^\circ$, using $U_1^p=1+\lambda f$. Consequently
$$
 \|h-x\|\le p^{-(1-a)/p+\epsilon}<1.
$$
By the almost inclusion for $R^\circ$ above, $h-x\in\omega^\delta S$ for any $0<\delta<(1-a)/p-\epsilon$ in $\mathbf Z[1/p]$. This proves the second part of (3) and $h\in S$.

Expand $T_{N_j}(Y_j)^d$ as a sum of products of $d$ conjugates, with weights the corresponding conjugates of $w_{N_j}$. Modulo $f R_{N_j}$ one has $U_{s_j}^{p^{s_j}}=1$. Thus a product of $d$ conjugates of $Y_j$ is congruent to the evaluation of a group algebra product as in (2). Its representative obtained by folding exponents at $p^{s_j}$ has norm at most $p^{s_j}M(a_j)^d$. All weights have norm at most $p^\epsilon$. The nonarchimedean triangle inequality gives
$$
 h_j^d\in fR_{N_j}+
 \{y:\|y\|\le p^{ad/p+d\epsilon+s_j} M(a_j)^d\}.
$$
Apply $T_{N_j}$ once more. It fixes $h_j^d$, carries the principal ideal into $fR$ and costs at most $p^\epsilon$. There is no factor involving $[R_{N_j}:R]$. The resulting error is bounded by $p^{ad/p+(d+1)\epsilon}p^{s_j}M(a_j)^d$, tending to zero by (1). Hence $h^d\in fR$ by the closedness arranged at the start, and $h^d\in f S$ by saturation. This proves (3). $\square$


## 4. The closed radical and its ideal lattice

**Proposition 3.** For any ideal $I$ of a perfectoid Tate ring $A$, the quotient $A/\overline{\sqrt I}$, with its quotient topology, is perfectoid. The closure $\overline{\sqrt I}$ is the intersection of the kernels of the bounded rank-one multiplicative seminorms vanishing on $I$.

**Proof.** Put $S=A^\circ$, $L=\sqrt I\cap S$. For $f\in L$ choose $x\in S$ with $x^p\equiv f\bmod pS$. This uses [Scholze, *Étale cohomology of diamonds*, Remark 3.2](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf), which gives Frobenius surjectivity modulo $p$ even when $p$ is not a pseudouniformizer. Apply (3). We get $h\in L$ and $(h-x)^{p^k}\in pS\subseteq \pi^p S$. Enlarging $k$ if needed, we deduce $h-x\in\pi^{1/p^{k-1}}S$ since $S$ is power-root closed in $A$. Put $\beta=1/p^{k-1}$. Then
$$
                    f=h^p+\pi^{p\beta} f_1,\qquad f_1\in L .
$$
In fact $p\in\pi^p S$, and $L$ is saturated for division by any power or fractional power of $\pi$ that is a unit in $A$. Repeating the construction $1/\beta$ times and adding the roots with weights $1,\pi^\beta,\pi^{2\beta},\ldots$ gives $f\equiv h_0^p\bmod\pi^p S$ with $h_0\in L$.

For clarity, this also implies that for all $n,r\ge1$, the image of $L$ modulo $\pi^r S$ is generated as an ideal by the $p^n$-th powers of its elements. Indeed $f=h_0^p+\pi^p f'$ with $f'\in L$, so repeated substitution proves the assertion for $n=1$ at all precisions. To pass to $n+1$, let $M$ be the ideal generated by $p^{n+1}$-st powers of elements of $L$. Expressing each $g\in L$ as $y^p+\pi^p g'$, we have $g^{p^n}\in M+\pi^p L$. Using the inductive assertion modulo $\pi^p$ gives $L\subset M+\pi^p L$, since $L$ is $\pi$-saturated. Iteration gives the assertion for every $r$.

Thus [Česnavičius–Scholze, Prop. 2.1.11(c)](https://arxiv.org/abs/1912.10932) shows that the $\pi$-adic completion of $S/L$ is integral perfectoid. It equals $S/\overline L$. Since $S$ is open, $\overline L=S\cap\overline{\sqrt I}$ inside $A$. This shows that $\overline L$ is $\pi$-saturated because $\pi$ is invertible in $A$, so $S/\overline L$ is $\pi$-torsion-free. Inverting $\pi$ gives the claim by the integral-to-Tate criterion. A uniform Tate ring is separated by its bounded rank-one seminorms. All such kernels in $A$ containing $I$ contain $\overline{\sqrt I}$, giving the equality. $\square$

In particular a closed radical ideal is spectrally reduced. This would answer [Dine, *Topological spectrum and perfectoid Tate rings*, Question 2.20](https://arxiv.org/abs/2009.01813) in the perfectoid Tate case. Proposition 3 also gives the stronger assertion for radicals that are not assumed closed.

**Lemma 4.** Closed radical ideals in $A$ are closed under finite sums and finite intersections. Their lattice is distributive.

**Proof.** Intersections are clear. For two such ideals $I,J$, the diagonal
$$
                  A/(I\cap J)\longrightarrow A/I\times A/J
$$
has closed image. In fact take the spectral norms normalized at $\pi$. Every bounded multiplicative seminorm killing $I\cap J$ kills $I$ or $J$, so the map is isometric for the maximum norm, and the source is complete by Proposition 3. The inverse image of this diagonal under $a\mapsto(a\bmod I,0)$ is $I+J$, so $I+J$ is closed. To check radicality set $I_0=I\cap S,\ J_0=J\cap S$. The $\pi$-adic completion of $S/(I_0+J_0)$ is integral perfectoid by [Česnavičius–Scholze, Prop. 2.1.11(b)](https://arxiv.org/abs/1912.10932), applied to $S/I_0$ and $S/J_0$. These two rings are integral perfectoid by the preceding proof. Since $I+J$ is closed, $\overline{I_0+J_0}\subseteq (I+J)\cap S$. After inverting $\pi$ this inclusion is an equality because $I_0[1/\pi]=I$ and $J_0[1/\pi]=J$. Thus the completed tensor product after inversion is $A/(I+J)$. This ring is reduced. The usual distributivity for radical ideals with join given by the radical of the sum now yields the assertion. $\square$

## 5. Ordered roots and perfectoidization

Here are details of the standard perfectoid constructions used in the remaining argument. Given an integral finite model $F_0$ over $A^\circ$, first take its integral perfectoidization by [Bhatt–Scholze, *Prisms and prismatic cohomology*, Thms. 1.17 and 10.11](https://arxiv.org/abs/1905.08229). Complete for $\pi$, then invert $\pi$; write $P(F_0)$ for the resulting Tate ring. The $\pi$-adic completion is integral perfectoid by [Česnavičius–Scholze, Prop. 2.1.11(e)](https://arxiv.org/abs/1912.10932), since we chose compatible roots. Any $\pi$-power torsion can first be removed before inverting $\pi$. Indeed it is killed by $\pi$ in the reduced completed ring, and its quotient is again perfectoid by the torsion-free quotient property of integral perfectoid rings, as in [Česnavičius–Scholze, §2.1.3](https://arxiv.org/abs/1912.10932). The resulting Tate ring is perfectoid by the integral-to-Tate criterion. Equip it with the integral closure of the image of the completed model as plus ring.

In particular, for a perfectoid valued field pair $(K,K^+)$ over $(A,A^\circ)$, maps of this affinoid pair to $(K,K^+)$ in the ring direction correspond to $A^\circ$-algebra maps $F_0\to K^+$. This follows from universality once we check that $K^+$ is integral perfectoid and $\pi$-adically complete. The inclusions $\pi K^\circ\subseteq K^+\subseteq K^\circ$ imply completeness. For $y\in K^+$, write $y=a^p+\pi^p b$ with $a,b\in K^\circ$. Then $a^p\in K^+$, so $a\in K^+$ by integral closedness. Choose $c\in K^\circ$ with $b-c^p\in\pi^p K^\circ$. We have $a+\pi c\in K^+$, and
$$
                      (a+\pi c)^p\equiv y\pmod{\pi^p K^+}.
$$
Indeed, the cross terms lie in $p\pi K^\circ\subseteq\pi^p K^+$, and $\pi^p(b-c^p)\in\pi^{2p}K^\circ\subseteq\pi^p K^+$. Injectivity of $K^+/\pi\to K^+/\pi^p$ follows by dividing by $\pi$ and using integral closedness. The integral perfectoid criterion in Česnavičius–Scholze §2.1.2 applies.

Passing to $K^\circ$ gives the same assertion for rank-one points with the maximal plus ring. A map of the original base to a valued field may be extended to a completed algebraic closure, with an extension of the valuation subring in higher rank. These algebraically closed field pairs suffice to test surjectivity on points.

### A direct proof of seminormality in Lean

Theorem [ScottishTwenty.Laurent.perfectoid_swan](../../LocalPerfectoid/Questions/Q20/SwanLimit.lean) proves the square-cube criterion over any complete Hausdorff perfectoid Tate ring $A$, including rings with $p$-torsion. It uses a binary Laurent cover and approximation. This step is independent of the ordered-root construction below.

Write $S=A^\circ$. Suppose $f_i,g_i\in S$ are compatible sequences of $p$-power roots with $f_0$ invertible in $A$. Put $u=g_0/f_0$. For the cut at $|u|=1$ write $B,C$ for the completed sides, with $u$ power-bounded on $B$ and $u^{-1}$ power-bounded on $C$, and $E$ for the completed overlap. For a pseudo-uniformizer $w$ satisfying $w^{2p}\mid p$ in $S$, [LaurentCut.lean](../../LocalPerfectoid/Questions/Q20/LaurentCut.lean) proves
$$
 w^3 E^\circ\subseteq \operatorname{im}(B^\circ\oplus C^\circ\xrightarrow{(i,j)\mapsto i-j} E).
$$

In $A[1/u]$ put $v_n=f_n/g_n$ and take $D$ to be the union of the images of $S[v_n,v_n^{-1}]$. This subring is open in the overlap topology. For $z^p=w^{2p}b$ in $D$, choose a common sufficiently high level $n$ with polynomial representatives $P(v_n)=v_n^kz$ and $Q(v_n)=v_n^l b$. The polynomial
$$
 (X^lP)^p-w^{2p}X^{(l+k)p-l}Q
$$
vanishes at $v_n$. The relation-clearing lemma gives divisibility by $g_nX-f_n$ after multiplication by $w^p$. Inverse Frobenius from $S/w^{2p}$ to $S/w^2$ and evaluation at the next level give $w\mid v_n^{l+k}z$ in $D$. The unit $v_n$ can be removed here. This is [Laurent.lower](../../LocalPerfectoid/Questions/Q20/LaurentBounds.lean). The bounded-loss lemma applied to this implication puts every power-bounded element of the overlap in $w^{-3}D$. Split each Laurent polynomial according to the sign of the exponent. The appropriate roots on the two sides are power-bounded since their $p^n$-th powers are. The image of the integral difference map is an open subgroup by strictness of the difference map, hence closed. Density and reflection of power-boundedness under completion give the displayed inclusion.

Now let $a^3=b^2$, scaling so that $a\in S$. Fix a pseudo-uniformizer $\pi$ with compatible roots $\pi_i$ and $\pi^p\mid p$. For precision $n$, take $f_i=\pi_i^{2(n+1)}$ and approximate $a$ by $g_0$ with compatible roots using the relative approximation theorem. The estimate in [SwanApprox.lean](../../LocalPerfectoid/Questions/Q20/SwanApprox.lean) makes $a/f_0$ power-bounded on $B$ and $a$ invertible on $C$. On $C$ put $y=b/a$. Then $y^2=a$, $y^3=b$, and $y/\pi^{n+1}$ is power-bounded on $E$. With $w=\pi_2$, we have $w^{2p}\mid p$ and $w^3\mid\pi$ even at $p=2$. Thus $y/\pi^n=i-j$ for integral sections $i,j$. Glue $\pi^n i$ and $y+\pi^n j$ to $z_n$. The diagonal embedding reflects power-boundedness, so $z_n\in S$ and both errors $z_n^2-a,z_n^3-b$ lie in $\pi^n S$.

Finally
$$
 (x-y)^3=4(x^3-y^3)-3(x+y)(x^2-y^2)
$$
shows that $z_{3n}$ is Cauchy. Its limit solves both equations, and scaling back gives the assertion. No division by $2$ or $3$ occurs.

### Ordered factorizations

Choose monic polynomials $f_\ell\in A^\circ[T]$ of positive degrees $n_\ell$, $1\le \ell\le m$. Write
$$
 D_0=A^\circ[T_1,\ldots,T_m]/(f_1(T_1),\ldots,f_m(T_m)), \qquad D=D_0[1/\pi].
$$
Let $E_0$ be the finite algebra representing simultaneous ordered factorizations of all the $f_\ell$ into linear factors. It is obtained by adjoining one root at a time and dividing out that monic linear factor. Set $P=P(E_0)$ and $Q=P(D_0)$. Let $x_{\ell,i}\in P$ be the ordered roots. The finite group $G=\prod_\ell S_{n_\ell}$ acts by permutations, transitively on
$$
                  \Omega=\prod_\ell\{1,\ldots,n_\ell\}.
$$
Here $i\in\Omega$ picks a root $x_{\ell,i_\ell}$ for each polynomial. Write $o=(1,\ldots,1)$ and $H=\operatorname{Stab}_G(o)$. The natural maps identify
$$
                       P^G=A,\qquad P^H=Q.
 \tag{5}
$$
To see this, the ordered splitting space covers both the base and the space of chosen roots in the $v$-topology. Indeed these are maps of affinoid perfectoids and are surjective on adic points, by extending to algebraically closed fields and factoring the polynomials there. On pairs of points over the same field with the same image, their orderings differ by a permutation in $G$, respectively $H$, including when there are repetitions. The valued-field universal property just proved identifies the maps on the entire perfectoidization when the ordered roots agree. Thus invariant functions have equal pullbacks on the fibre product, as can be checked on field points, and descend by the same $v$-sheaf theorem. Conversely the descended functions are invariant. The identifications respect the topology by the rank-one sup norms.

For $i,j\in\Omega$ define ideals of $P$
$$
 I_{ij}=(\,x_{\ell,i_\ell}-x_{\ell,j_\ell}:1\le\ell\le m\,),\quad
 L_{ij}=\sqrt{I_{ij}},\quad K_{ij}=\overline{L_{ij}} .
$$
By Proposition 3 and Lemma 4 the $K_{ij}$ are closed radical ideals, with $K_{ij}\subset K_{ik}+K_{kj}$. Indeed the latter sum is closed radical and contains $I_{ij}$.

## 6. Approximation while preserving root collisions

If $q\in Q$, denote by $q_i\in P$ the image under the map picking the roots labeled by $i$. Then $q_i-q_j\in K_{ij}$. In fact the two choices agree on field points of $P$ where all the selected roots coincide, so use the universal property and Proposition 3. The tuple $(q_i)$ is $G$-equivariant.

**Lemma 5.** Suppose $(z_i)_{i\in\Omega}$ has $z_i-z_j\in K_{ij}$. It can be approximated arbitrarily closely in $P^\Omega$ by tuples $(y_i)$ with $y_i-y_j\in L_{ij}$.

**Proof.** Each such $z$ is a sum of terms $a\mathbf 1_U$, with $U\subset\Omega$ and $a\in\bigcap_{i\in U,j\notin U} K_{ij}$. Prove this by induction on the size of the index set. Remove $k$ and decompose the restricted tuple. For a term on the smaller set put
$$
 H=\bigcap_{i\in U,\ j\notin U,\ j\ne k}K_{ij},\qquad
 B=\bigcap_{i\in U}K_{ik},\qquad
 C=\bigcap_{j\notin U,\ j\ne k}K_{jk}.
$$
An empty intersection is the whole ring. The old coefficient $a$ belongs to $H$. Since each $K_{ij}\subset K_{ik}+K_{jk}$, distributivity gives $H\subseteq B+C$, and hence
$$
 a\in H\cap(B+C)=(H\cap B)+(H\cap C).
$$
Choose $a=b+c$ with $b\in H\cap B$ and $c\in H\cap C$. The terms $b\mathbf 1_U+c\mathbf 1_{U\cup\{k\}}$ now respect every cut condition. Their coefficients lie in $H$ for all the old pairs, and the conditions involving $k$ follow from $B$ and $C$, respectively. The remaining error is supported at $k$ and belongs to all $K_{ik}$, giving one more allowed term. The one-point case is immediate.

For each term the intersection of the $K_{ij}$ across that cut equals the closure of the intersection of the $L_{ij}$. Indeed the intersection of the $L_{ij}$ is the radical of the product of the $I_{ij}$ across the cut, and a rank-one point kills that product precisely when it kills at least one factor. Apply Proposition 3. Approximate the finitely many coefficients in these intersections. $\square$

The exact tuples satisfying the $L_{ij}$ conditions form a subring $V\subset P^\Omega$ stable under simultaneous permutation of indices and action on coefficients. Let $W=V^G$. We claim its projection to $o$ is dense in $Q=P^H$.

Write $r=p^{v_p(|G|)}$, possibly $1$. For $q\in Q^\circ$, choose $q'\in Q^\circ$ with $(q')^r\equiv q\bmod\pi Q^\circ$. Such a choice exists by repeated Frobenius surjectivity. Approximate $(q'_i)$ by $y\in V$ modulo $\pi(P^\circ)^\Omega$ using Lemma 5. The elementary symmetric polynomial of degree $r$ in the $|G|$ tuples $(g y)_{g\in G}$ belongs to $W$ and is congruent to $\binom{|G|}{r}(q_i)$ modulo $\pi(P^\circ)^\Omega$. The binomial coefficient is a unit since its reduction modulo $p$ is $|G|/r\bmod p$. Divide by it. Projection gives the desired approximation modulo $\pi Q^\circ$, since the spectral norms agree under (5). Reapply to the normalized error to all precisions. All partial sums are still projections of elements of $W$. This avoids any assumption that the group order is invertible.

## 7. Subintegrality and conclusion

The image in $Q$ of the projection $W\to P,\ y\mapsto y_o$ is an algebra $F$ containing the image of $D$. We check the **algebraic** subintegrality of $D\to F$. First $P$ is integral over $A=P^G$ by the orbit polynomial of every element. Hence $P$ is integral over $F$ and $F$ is integral over $D$.

Recall that for a finite group acting on any commutative ring $P$, two homomorphisms $P\to k$ to an algebraically closed field which agree on $P^G$ differ by an element of $G$. For a quick proof, given any finite list $a_1,\ldots,a_t\in P$, apply the two homomorphisms to the invariant polynomial
$$
                 \prod_{g\in G}\left(Z-\sum_j X_j g(a_j)\right).
$$
Unique factorization shows one group element relates both lists of values. The finite intersection property in the finite set $G$ gives one group element working for all lists.

For any $D\to k$, first extend its restriction on $A$ to $P\to k$ by integrality and (5). Every prescribed root of each $f_\ell$ occurs in its ordering. Permuting therefore gives an extension of the prescribed $D$-point via $D\to F\to P$. Conversely two $F$-points over the given $D$-point extend to $P$ and are related there by a permutation $g$. The tuples of roots at $o$ and $go$ agree under evaluation. Since $y_o-y_{go}\in\sqrt{I_{o,go}}$ for $y\in W$, and $g(y_o)=y_{go}$, the two evaluations agree on $F$. This argument uses all algebraically closed fields, without a continuity hypothesis.

Thus $D\to F$ is integral, bijective on spectra with purely inseparable residue extensions. All residue fields of $A$ are perfect. In residue characteristic $p$ this follows from semiperfectness of $A^\circ/p$ by localization and passage to residue fields. The remaining fields have characteristic zero. Since $D$ is finite over $A$, its residue fields are perfect too. The residue extensions are therefore trivial. Since $F$ is reduced, the inclusion of this subintegral extension in $Q$ factors through $D^{\mathrm{sn}}\to Q$. For example, the seminormalizations of $D$ and $F$ are canonically isomorphic by subintegrality. Consequently the image of $D^{\mathrm{sn}}$ is dense in $Q$.

Now choose generators of the original $C$ over $A$. After multiplying each by a power of $\pi$, one can arrange monic equations with coefficients in $A^\circ$. Hence $C=D/J$ for some $D$ of the form above and an arbitrary ideal $J$. Put
$$
                   Q_C=Q/\overline{\sqrt{JQ}} .
$$
This is perfectoid by Proposition 3, hence seminormal. The induced $C^{\mathrm{sn}}\to Q_C$ has dense image since its restriction along $D^{\mathrm{sn}}\to C^{\mathrm{sn}}$ already does.

It remains to compare the topology. Each algebraic $C$-point in a complete algebraically closed nonarchimedean field whose restriction to $A$ is bounded extends uniquely to $B=C^{\mathrm{sn}}$ by subintegrality. It extends to $Q$ by the valued-field universal property, since the scaled generators satisfy integral monic equations and are therefore bounded by one. This map kills $\overline{\sqrt{JQ}}$ and the induced map from $Q_C$ agrees with the prescribed $B$-point. Conversely every bounded rank-one point of $Q_C$ restricts to such a point after extending the completed residue field. In particular the pullback to $B$ of the spectral unit ball of $Q_C$ is
$$
 U=\{b\in B:\ |b|\le1\text{ for every rank-one seminorm on }B
                     \text{ bounded by one on }A^\circ,\ 0<|\pi|<1\}.
$$
We have $B^+\subseteq U$ and $\pi U\subseteq B^+$. To prove the latter, if $\pi b$ is not integral over $A^\circ$, the valuative criterion for integral dependence gives a valuation on $B$ nonnegative on $A^\circ$ with $v(\pi b)<0$ in additive notation. Since $\pi^N b$ is integral for large $N$, we have $v(\pi)>0$. Every element of $B$ has valuation bounded below by an integral multiple of $v(\pi)$, by the same clearing of denominators. Set
$$
 v_1(x)=\sup\{m/n:\ n>0,\ m\in\mathbf Z,\ n v(x)\ge m v(\pi)\}.
$$
The lower bounds ensure that this takes values in $\mathbf R\cup\{+\infty\}$. For finite cuts, enclose each value from above and below by rational multiples of $v(\pi)$, interpreted after clearing denominators. Adding these bounds and taking arbitrarily small gaps gives $v_1(xy)=v_1(x)+v_1(y)$. If one cut is infinite the lower bound on the other implies the product cut is infinite. The valuation inequality for sums follows by taking common lower bounds. Thus $v_1$ is a rank-one semivaluation, possibly with larger support, and $v_1(\pi)=1$. Since $v(\pi b)<0$, the cut for $b$ satisfies $v_1(b)\le-1$, even if $v(\pi b)$ is infinitesimally negative compared with $v(\pi)$. It contradicts $b\in U$. Thus the two lattices induce the same topology. Completion of the dense image gives
$$
                     B^{\widehat u}\cong Q_C
$$
as topological rings, proving the proposed theorem. $\square$

## 8. Relation to the recent finite-algebra computations

[Ishizuka and Navarro Chafloque, *On Perfectoidization of Finite Algebras over a Perfectoid Ring*, arXiv:2606.12229v3](https://arxiv.org/abs/2606.12229), Theorems 2.11 and 2.15 and §3.2, explain why one might look first at denominators and split extensions. For $C=A[T]/(T(T-f))$, after reduction the Swan ring is $A\times_{A/\sqrt{fA}}A$. The two components agree precisely along the ordinary radical because subintegrality is tested on all field points. Its uniform closure is the corresponding fibre product over $A/\overline{\sqrt{fA}}$. Thus the topological ideal assertion is already central for a quadratic polynomial. Conductor bounds alone do not change a topological condition on a collision locus into the requisite algebraic condition. Lemmas 1–2 supply that conversion, and the tuple decomposition imposes it simultaneously on every pair of roots.

**Checks of scope.** The polynomial presentation is a cover of an arbitrary finite algebra by a finite free algebra. The final quotient ideal need not be finitely generated or closed. No generic étaleness, regular discriminant or bounded torsion condition on the original algebra has been used. Only the auxiliary Kummer tower is étale, after passing to $S[1/p]$. In particular the reduction in Lemma 2 and the symmetric polynomial argument are needed where $p$ is not a unit. The argument uses the perfectoid Tate convention of [Kedlaya's Question 20](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20). It makes no claim about the ordinary nonuniform completion.

## 9. Tame ramification in Lean

The [almost-root estimate and ramified applications](../Problem20Tame.md) prove additional nonsplit cases, including arbitrary quadratic equations at $p=2$ with $2$ invertible in the Tate base. The general splitting construction in this note remains a proposed argument.

The [wild cyclic argument](../Problem20Tame.md#wild-cyclic-actions) constructs corrections at the fixed locus by Swan division in a reduced quotient of sequences. [Cyclotomic descent](../Problem20Tame.md#removing-the-cyclotomic-hypothesis) proves the conclusion whenever $p$ is invertible and the base embeds as the fixed ring of an action of order $p$.

## 10. Constructing a perfectoid cyclic splitting cover in Lean

Assume $A$ is complete Hausdorff perfectoid and $p$ is invertible in $A$. Let $B$ be an integral $A$-algebra with $A\hookrightarrow B$ and an $A$-endomorphism $g$ satisfying $g^p=1$, $B^g=A$. The theorem [Envelope.cover](../../LocalPerfectoid/Questions/Q20/PrimeCover.lean) constructs a perfectoid Tate ring $P$, an $A$-algebra map $B\to P$ and a continuous action of the cyclic group of order $p$ on $P$ with $A=P^G$ topologically. The algebra $B$ need not be reduced, finite, étale, or given a topology. The map $B\to P$ need not be injective.

First send $B$ into the integral closure $R$ of $A$ in
$$
 \prod_{i\in\mathbf Z/p}\prod_{\mathfrak r\in\operatorname{Spec}B}
 \kappa(\mathfrak r)
$$
by taking the residues of the $g^i b$. Its kernel is the nilradical, so the map is injective on $A$. Translation of the first index gives the action. The ring $R$ is reduced and Swan-seminormal by coordinatewise square-cube division and integrality of the resulting square root. Write $T$ for the image of $B$. A fixed element in $T$ still comes from $A$ by averaging a lift.

Take the subalgebra $C\subset R$ of elements $x$ such that for every prime $\mathfrak q$ of $A$ there exist $s\in A\setminus\mathfrak q$ and $b\in T$ with
$$
 sx-b\in\sqrt{\mathfrak q R}.
$$
This contains $T$ and is stable under the action. If $x^2,x^3\in C$, then over each reduced fibre there is an identity $sx+x^3Q(x^2)=0$ for some $s\notin\mathfrak q$, $Q\in A[X]$. Indeed take a monic equation for $x^2$ and discard the powers of $X$ below the first coefficient outside $\mathfrak q$. Multiplying by $x$ permits removing the common power of $x^2$ in the reduced fibre, even along the zero locus of $x$. Clearing the remaining scalar denominators gives $x\in C$. Thus $C$ is Swan-seminormal. If $x$ is fixed, summing the congruence over the orbit gives $psx$ scalar on the reduced fibre. Since $ps\notin\mathfrak q$, [integral descent](../../LocalPerfectoid/Questions/Q20/TwentyDescentSwan.lean) and seminormality of $A$ give $x\in A$.

The [wild cyclic theorem](../../LocalPerfectoid/Questions/Q20/PrimeAction.lean) now applies to $C$. Give $C$ the topology defined by the integral closure of $A^\circ$. Its intersection with $A$ is $A^\circ$, so the embedding of $A$ in the separated completion $P$ is closed. The action extends continuously. The sum of the translates of any element of $P$ belongs to $A$ by density and closedness. Dividing by $p$ for fixed elements gives the claim.

Consequently [Envelope.perfectoid](../../LocalPerfectoid/Questions/Q20/PrimeSplit.lean) proves the uniform completion assertion for integral Swan extensions if each integral element satisfies an equation split by such an ordinary cyclic algebra. The algebra may vary with the element. For a monogenic Swan quotient only the equation of the generator is needed. This proves an additional nonsplit case. Constructing covers for arbitrary equations remains open in this formalisation.

## 11. Frobenius before completion and an arbitrary radical

Let $A$ be a Tate ring and $B$ an integral $A$-algebra. Write $T$ for the integral closure of $A^\circ$ in $B$, giving $B$ its usual topology with integral lattice $T$. For a pseudo-uniformizer $v$ with $v^p\mid p$ in $A^\circ$, [completion_iff_roots](../../LocalPerfectoid/Questions/Q20/CompletionCriterion.lean) proves that uniformity of $B$ and perfectoidness of its separated completion together are equivalent to
$$
 \forall x\in T\quad\exists y\in T\quad x-y^p\in v^pT.
$$
For a complete Hausdorff perfectoid base with $p$ invertible we can use $pT$ itself in this test.

The reverse implication from the completion to a root in $T$ works for any Huber pair with perfectoid completion and any $t\in T$ dividing $p$ that is a unit in $B$. Write $\widehat T$ for the closure of the image of $T$ in $\widehat B$. Its inverse image in $B$ is exactly $T$ since the map to the completion induces the original topology and $T$ is an open subgroup. The ring $\widehat T$ is integral perfectoid. Thus the two open conditions
$$
 y\in\widehat T,\qquad (x-y^p)/t\in\widehat T
$$
have a simultaneous solution. By density the solution can be chosen in the image of $B$, and both conditions pull back to $T$. This proves [reflect_frobenius](../../LocalPerfectoid/Questions/Q20/Reverse.lean), including with $p$-torsion.

Now assume $A$ complete Hausdorff perfectoid and $p$ invertible. Let $B=A[b]$ be Swan-seminormal with $b^p=a\in A$, allowing any relations in addition to this one. Theorem [perfectoid_radical](../../LocalPerfectoid/Questions/Q20/Radical.lean) proves the uniform completion assertion even when $a$ is a zero divisor.

* If $\zeta^p=1$ and $\zeta-1$ is a unit in $A$, the full algebra $R=A[T]/(T^p-a)$ gives a cyclic splitting algebra as in Section 10. The substitution $T\mapsto\zeta T$ has fixed ring $A$ by comparing coefficients of degree less than $p$. The same symmetry forces the middle coefficients of $\prod_{i=0}^{p-1}(X-\zeta^iT)$ to vanish. Evaluation at $T$ determines the constant coefficient without division by $T$. Apply [monogenic descent](../../LocalPerfectoid/Questions/Q20/KummerDescent.lean).
* In general take $E=A[Z]/\Phi_p(Z)$ and $D=B[Z]/\Phi_p(Z)$. With its module topology $E$ is perfectoid. The power-bounded subring of $E$ is integral over $A^\circ$ by the action of the cyclotomic conjugates. Hence the integral closures of $A^\circ$ and $E^\circ$ in $D$ agree. The trace duality argument gives Swan seminormality of $D$, and the image of $b$ still generates it over $E$.
* Apply the first step over $E$. The preceding reflection result gives surjective Frobenius modulo $p$ on the common integral closure in $D$. [Cyclotomic descent](../../LocalPerfectoid/Questions/Q20/CycloDescent.lean) gives the same result for $T$. The precompletion criterion concludes.

Here the Swan condition is imposed on the monogenic quotient itself. An arbitrary seminormalization of such a quotient may have further generators.

## 12. Seminormalization and arbitrary support

### The full radical algebra and its seminormalization

Let \(C\to B\) be integral with nil kernel such that each element of \(B\)
has a single rational value on the entire reduced fibre at every prime of
\(C\). These conditions are `Subintegral`. For each Swan-seminormal ring
\(P\), every map \(C\to P\) extends uniquely to \(B\). Indeed, first
extend to the product of algebraic closures of the residue fields of \(P\),
then take the integral closure of \(P\) in that product. The reduced-fibre
condition transports by contraction of primes, and `integral_descent`
returns the extended values to \(P\). Uniqueness holds for any reduced
target by passing to residue fields. A concrete object `SwanObject.ring C`
is obtained by imposing the reduced-fibre condition on the integral closure
of \(C\) in the product of its residue fields. It satisfies Swan's condition,
and `SwanObject.universal` proves the mapping property.

A cyclic action on \(C\) thus extends to the seminormalization, preserving the
period. To control its fixed elements we embed the seminormalization into
the equivariant Swan enlargement of `Envelope.cyclic`. The map is injective
because the original map kills precisely nilpotents and every geometric
point extends uniquely. Equivariance follows from uniqueness. In particular
the larger fixed ring has no new elements. Cyclotomic base change preserves
the required lifting and uniqueness properties, by the two compatible
root-adjunction universal properties (`Cyclo.base_swanMap`).

For a complete Hausdorff perfectoid Tate ring \(A\) with \(p\) invertible
and any \(a\in A\), `SwanObject.perfectoid_radical` proves perfectoid
uniform completion for the seminormalization of \(A[X]/(X^p-a)\), even
if the original algebra has nilpotents. The more general
`perfectoid_subintegral_radical` accepts any Swan-seminormal target of a
subintegral map from this algebra. The nil-kernel hypothesis here refers
to the full radical algebra.

### Removing full support

The full-support assumption can be dropped. Suppose \(b\in B\) satisfies
\(b^p=a\) with \(a\in A\), and every element of \(B\) has a single
rational value on each reduced fibre over \(A[b]\). The map from the
full radical algebra to \(B\) can now have arbitrary kernel.

The key analytic observation is `Image.dense`. A uniform complete
Hausdorff Tate ring receiving a continuous dense map from a perfectoid
ring is perfectoid. Approximate a power-bounded target element by a
source element, whose bound need only hold in the target. Relative sharp
approximation gives an equally close element carrying compatible roots
after multiplication by an integral unit. Correct that unit using
Frobenius in the source. This produces the required root modulo the
image of the chosen pseudo-uniformizer. Applied to the closed image,
this shows the closed image is itself Swan-seminormal.

In general let \(C\to B\) be any homomorphism of integral \(A\)-algebras
with perfectoid uniform completion of \(C\). If its image contains a
subring \(D\) over which \(B\) is subintegral, the closed image of
\(\widehat C\) in \(\widehat B\) contains the image of \(D\).
The latter map thus extends to \(B\) by the Swan lifting property.
Uniqueness in the reduced ring \(\widehat B\) identifies this extension
with the completion map. Hence \(\widehat C\to\widehat B\) is dense,
and the same analytic argument proves perfectoidness of \(\widehat B\).
This is `perfectoid_of_subintegral_image`.

Taking \(C\) to be the seminormalization of the full radical equation,
the map to a Swan-seminormal \(B\) exists by universal lifting.
Taking \(D=A[b]\) now proves `perfectoid_radical_fibres`. No finiteness
of \(B\) or nonvanishing of the radicand is required.

## 13. Tame cyclic actions without roots of unity

Let $A$ be complete Hausdorff perfectoid with $p$ invertible, $B$ an integral Swan-seminormal algebra containing $A$, and $g$ an $A$-endomorphism of $B$ with $g^m=1$ and fixed ring $A$. For $m>0$ prime to $p$, [perfectoid_tame](../../LocalPerfectoid/Questions/Q20/TameGeneral.lean) proves perfectoid uniform completion. Together with the wild theorem this covers every prime period. No freeness of the action on points is required.

Put $S=A^\circ$ and $T$ equal to its integral closure in $B$. The action restricts to $T$ with invariants $S$. In the product of algebraic closures of the residue fields of $B$, let $R$ be the integral closure of $T$. This is a reduced Swan-seminormal ring. The map $T\to R$ is injective and reflects divisibility by $p$. Indeed if $x/p$ belongs to $R$ for $x\in T$, then $x/p\in B$ is integral over $T$. Choose a primitive $m$-th root in each factor, giving $z\in R$. Write $w=(z^i)_{0\le i<m}$. Enlarge $T[w]\subset R^m$ to the [Swan lattice](../../LocalPerfectoid/Questions/Q20/TameTrace.lean) $L$ by the fibre condition of Section 10 over $T$. The sum of coordinates maps $L$ to $T$. For polynomials in $w$ this is the character sum formula. In general sum the defining congruence at each prime of $T$ and apply integral descent to the sum in $R$.

For $b\in T$, put $c=b/m$ and $P_c(X)=\sum_{k<m}g^k(c)X^k$. Then $x=P_c(w)$ has sum $b$. The identity $wP_{g(c)}(w)=P_c(w)$ shows that
$$
 x^m=w^{\sum_{i<m}i}\prod_{i<m} P_{g^i(c)}(w).
$$
The product polynomial is fixed under $g$. Thus $x^m$ comes from $W=S[X]/(X^m-1)$. This [finite free algebra is integral perfectoid](../../LocalPerfectoid/Questions/Q20/RootPerfect.lean). On the power basis the substitution $X\mapsto X^q$ with $pq\equiv1\pmod m$ supplies exact roots, so one can use coefficientwise approximation over $S$.

Apply the sharp approximation and fraction arguments of Section 9 over $W$ and $L$. For the same scalar $a$ from the compatible roots in $S$ and the same fixed exponent $N$ as in the tame precision bound, obtain $p\mid (a^r x-y^p)^N$ in $L$. For the sum $v\in T$ of the coordinates of $y$, [trace_error](../../LocalPerfectoid/Questions/Q20/TracePrecision.lean) gives
$$
 p\mid (a^r b-v^p)^{p^N}.
$$
Indeed raise the coordinate congruences to exponent $p^N\ge N$ modulo $p$, sum using Frobenius, then reflect divisibility from $R$. Now cancel powers and rescale in $T$ using integral closedness in $B$. This avoids any integral closedness assumption on $L$. The change of precision gives Frobenius surjectivity modulo $p$ in $T$, so Section 11 applies.

## 14. Seminormalizations of tame radical equations

For $p$ invertible and $m>0$ prime to $p$, the seminormalization $B$ of $A[X]/(X^m-a)$ has perfectoid uniform completion, for arbitrary $a\in A$. Its element $t$ coming from $X$ need not generate $B$. To prove [radical_sum](../../LocalPerfectoid/Questions/Q20/CharacterSplit.lean), take the auxiliary ring $R$ and the character lattice of Section 13 with $B$ in place of $T$. The universal property gives a family $F_i:B\to R$ with $F_i(t)=z^it$ by sending $X$ to $wt$ in the lattice. The coordinate sum gives
$$
 b_k=\sum_{i=0}^{m-1} (z^i)^k F_i(x)\in B,\qquad
 \sum_{k=0}^{m-1} b_k=m x.
$$
The identity at $i=0$ follows from uniqueness on the original radical algebra. If $x$ is integral over $A^\circ$, so is every $b_k$.

To see $b_k^m\in A$, evaluate at any two points of $R$ in a common algebraically closed field agreeing on $A$. Write $\alpha,\beta$ for the images of $t$ and $z_1,z_2$ for the two primitive roots. There is $u$ with $u^m=1$ and $\alpha=u\beta$, taking $u=1$ when both vanish. Match indices by $z_2^j=z_1^iu$. Under this permutation the two evaluations of $F_i(x)$ and $F_j(x)$ agree by uniqueness on the original algebra, and the weighted sums differ by a factor $u^k$. Their $m$-th powers agree. By [geometric descent](../../LocalPerfectoid/Questions/Q20/Geometric.lean) this implies the claim. Indeed a common geometric value over a prime is fixed by the Galois group of the residue field and hence rational because that field is perfect. On the reduced fibre it equals that scalar. Localize and clear denominators to obtain the scalar-fibre condition for integral descent.

Apply this decomposition to $x=b/m$ for integral $b$. The $m$-th powers of the summands lie in $A^\circ$ by integral closedness, so the tame precision bound of Section 9 applies. By Section 12 the same conclusion holds after imposing arbitrary further relations on the radical equation and then seminormalizing. [TameFibres.lean](../../LocalPerfectoid/Questions/Q20/TameFibres.lean) combines this with the wild case to cover every prime exponent.

## 15. Arbitrary finite solvable group actions

Let A be a complete Hausdorff perfectoid Tate ring of residue characteristic
p with p invertible in A. Let A → B be injective, with B Swan-seminormal
and a finite solvable group G acting by A-algebra automorphisms such that
B^G = A. Integrality follows from orbit polynomials. The theorem
[Solvable.perfectoid](../../LocalPerfectoid/Questions/Q20/Solvable.lean) proves uniformity for the topology
defined by the integral closure of A° in B, and perfectoidness of the
separated completion. It allows nontrivial stabilizers and infinite
integral algebras.

The core step, `Solvable.extension`, works for any finite group with a
normal subgroup H. Assume the assertion universally for H and G/H. The
fixed ring C = B^H is Swan by uniqueness of simultaneous square and cube
roots in reduced rings. The quotient action gives a perfectoid completion
K of C. Write D for the separated completion of B. The integral lattices
pull back exactly from B to C, so K embeds as a closed subring of D.
The completed group action has D^G = A and D^H = K. Indeed the sum over
each subgroup on the dense image lands in the original invariant ring,
and the closed image contains all such sums. Every positive integer is
a unit in A, so the sum on fixed points recovers the fixed elements after
division by the group order. In particular D is integral over A, and K°
is integral over A° by the same orbit-polynomial argument in D°.
Uniformity follows from integral closedness of the lattice, so D is reduced.

To apply the H assertion over K we need a Swan algebra. Embed D
equivariantly in the integral closure R of A in the product, indexed
by G, of the products of the residue fields of D. This ring is reduced
and Swan. Inside R form the usual fibrewise envelope of D over K. Its
H-fixed elements come from K. To see this, at each prime of K average
a representative from D over H on the reduced fibre. The resulting
scalar-fibre condition descends by Swan seminormality of K. The full
group G may move K. Intersect all G-translates of this envelope to get E.
Uniqueness of simultaneous square and cube roots in R shows E is still
Swan. It contains D, has E^H = K, and hence E^G = A.

The H assertion now gives a perfectoid completion P of E over K. The
integral closure of K° in E equals that of A° by integrality of K° over
A°. The precompletion Frobenius criterion modulo p therefore transfers
the result to the A topology. The completed G action on P has fixed
ring A. Each orbit polynomial of B splits in P by the composite B → D →
E → P. The scaled splitting theorem recovers the assertion for B. The
argument uses only the map from D to the Swan enlargement E.

Finally, induct on group order, using the extension step whenever a
proper nontrivial normal subgroup exists. A nontrivial simple solvable
group has prime order, exactly the case of `Tame.perfectoid_prime`.

[Solvable.of_splitting](../../LocalPerfectoid/Questions/Q20/SolvableCover.lean) applies to any integral
Swan A-algebra B when every element of the integral lattice satisfies an
equation splitting in a finite solvable invariant algebra over A. Both
the equation and the group may vary with the element. The splitting
algebra itself can be nonreduced. Indeed, first pass to its ordinary
uniform completion, a reduced ring with the same invariants by averaging.
Apply the equivariant enlargement with H = G, then the solvable theorem
and another completion. This constructs a perfectoid invariant cover to
which the original splitting maps. The scaled splitting theorem applies
element by element.

### All positive radical exponents

Assume p is invertible in the perfectoid Tate ring A, let m > 0 and take
any a in A. No hypothesis on the p-part of m is needed. The theorem
[Solvable.Radical.split](../../LocalPerfectoid/Questions/Q20/RadicalSplit.lean) gives a solvable splitting
equation for every element of a Swan-seminormal target B of a subintegral
map from A[X]/(X^m−a).

Write b for the image of X. In a reduced faithful extension R of B take
a primitive m-th root of unity z with the exact geometric sums of
`Tame.characters`. The integer m is a unit in the Tate ring. Consider
the finite solvable group G of affine transformations of ℤ/mℤ, with
coordinates (u,v) for x ↦ ux+v. Inside the product of copies of R indexed
by G take the A-algebra D generated by the two functions
Z(u,v) = z^u and Y(u,v) = z^v b. Right translation by (r,s) carries the
generators to Z^r and Z^s Y. Every map from D to an algebraically closed
field carries Z to a primitive m-th root by the geometric sums. Two maps
agreeing on A are therefore related by an element of G on both generators,
even over a zero of a. The geometric fibre criterion gives D^G = A.

The map from A[X]/(X^m−a) sending X to Y has nil kernel, as evaluation
at the identity recovers the original map into B followed by its
embedding in R. An equivariant Swan enlargement E of D preserves the
invariants. The map extends to an injection B → E by the Swan mapping
property and the nil-kernel criterion. Thus the orbit polynomial in E
gives the required solvable splitting. This proves perfectoid uniform
completion for B, and `perfectoid_power_fibres` allows an arbitrary
additional kernel when the scalar-fibre condition is imposed over the
actual subalgebra generated by the root. Finally `Solvable.split_of_power`
transports the splitting of the universal root to any Swan A-algebra
containing an element whose m-th power lies in the image of A.

## 16. Reduction to symmetric group actions

Fix a complete Hausdorff perfectoid Tate ring $A$, a residue prime $p$ and a
pseudo-uniformizer $w$. The following three assertions are equivalent by
[Ordered.symmetric_iff](../../LocalPerfectoid/Questions/Q20/GroupReduction.lean) and `Ordered.finite_group_iff`.

1. Every integral Swan-seminormal $A$-algebra has uniform topology defined
   by the integral closure of $A^\circ$ and perfectoid separated completion.
2. The assertion holds for injective extensions with an action of a finite group
   by $A$-algebra automorphisms whose fixed ring is $A$.
3. The assertion holds for these extensions when the group is $S_n$ for some $n$.

All three use the same $A$ and $w$. The reduction makes no invertibility
assumption on $p$ or on the group order. Neither a bound on the degrees
nor an injectivity hypothesis is needed for the algebra in (1).

### The ordered splitting algebra

Let $F\in A[X]$ be monic of degree $n$. For every prime $q$ choose an
enumeration of its roots with multiplicities over an algebraic closure of
$\kappa(q)$. In the product $D$ of these fields write the resulting
roots as $x_1,\ldots,x_n$. Reducedness makes $A\to D$ injective. In
$D^{S_n}$ take the $A$-subalgebra $R$ generated by
$y_i(\sigma)=x_{\sigma(i)}$. Translation on the right gives an action
permuting the $y_i$. Their linear factors multiply to $F$, so $R$ is
integral over $A$. Two maps $R\to K$ to the same field agreeing on $A$
differ by a permutation. Indeed the two lists of root values have the same
multiplicities, so the fibres over every value admit a bijection.
This accounts for repetitions even in inseparable fibres.

Pass to the concrete seminormalization $S$ of $R$. Each automorphism
lifts uniquely and the group identities follow from uniqueness. The
composite $A\to S$ is injective since the kernel of $R\to S$ consists
of nilpotents. Two maps from $S$ into an algebraically closed field agreeing
on $A$ still differ by a permutation, by uniqueness on the subintegral
extension. Thus they coincide on every invariant. The theorem
`Descent.geometric` now gives $S^{S_n}=A$, using Swan seminormality and
the perfect residue fields of $A$. This is `Ordered.symmetric`.

### The fixed ring after completion

Under (3), let $P$ be the perfectoid completion of $S$. The action extends
continuously, and the image of $A$ is closed because the integral lattice
pulls back to $A^\circ$. The coefficients of
$\prod_{g\in S_n}(X-gz)$ are continuous in $z\in P$ and lie in $A$ on
the dense image of $S$, hence everywhere. This proves integrality of $P$
over $A$. For invariant $z$, two maps $f,g:P\to K$ agreeing on $A$ give
$(X-f(z))^{n!}=(X-g(z))^{n!}$. Evaluation at $f(z)$ gives equality of
the values in any field. Since $P$ is reduced, `Descent.geometric` again
applies. This proves $P^{S_n}=A$ without dividing by $n!$. The argument
in `Ordered.complete_action` works for any finite group.

Finally each element of the integral lattice in (1) satisfies its own monic
equation. The construction gives a perfectoid splitting cover for each
equation. Apply `Descent.scaled_of_splitting` and
`Descent.perfectoid_of_scaled` to finish (3) implies (1).
The proof uses only the groups for the degrees actually chosen.
This is a reduction of the general problem. It leaves the nonsolvable
finite group case unsettled.

### Arbitrary monic equations of degree at most four

Suppose now that $p$ is invertible in $A$. For $n\leq 4$ the group
$S_n$ is solvable. Section 15 supplies the required completion, including
when $p$ divides $n!$. Thus every monic equation of degree at most four
admits a perfectoid splitting cover of this kind. The theorem
`Ordered.quartic` applies to any Swan quotient of the equation. The
theorem [Ordered.quartic_seminormalization](../../LocalPerfectoid/Questions/Q20/Quartic.lean) applies to the actual
seminormalization, with no hypothesis on the discriminant.

More generally, let $C=A[X]/(F)$, let $C\to S$ be a seminormalization
map, and let $S\to B$ be a surjection with $B$ Swan-seminormal.
The roots in a perfectoid splitting cover $P$ give maps $C\to P$ which
extend to $S$. Write $m:S\to P^n$ for the resulting tuple of maps.
The simultaneous evaluation theorem applied to the image of $X$ in $B$
gives an embedding $B\hookrightarrow R'$ into a reduced integral
extension and a map $e:P^n\to R'$ evaluating the root tuple at that
image. The two composites $S\to R'$ agree on $C$, so they agree on $S$
by uniqueness. Consequently every element of $B$ can be evaluated in this
same diagram. Scaled descent gives the assertion even if $B$ is no longer
monogenic. See `Ordered.perfectoid_quotient` and
`Ordered.quartic_quotient`.

## 17. Separate covers for the generators

Let $A$ be a complete Hausdorff perfectoid Tate ring and $B$ any integral $A$-algebra. Write $Y$ for its separated uniform completion. Suppose $B$ is subintegral over the subalgebra generated by a set $U$. For each $b\in U$, suppose $b$ is the image of some element of an integral $A$-algebra $C_b$ whose uniform completion is perfectoid. The sources and maps may vary arbitrarily. Then $Y$ is perfectoid. This is [Image.generated](../../LocalPerfectoid/Questions/Q20/ManyImages.lean).

Indeed let $M$ be the multiplicative monoid of all sequences of power-bounded elements of $Y$ with $r_{n+1}^p=r_n$. Taking the $p$-th power is bijective on $M$, with inverse the shift. Complete the monoid algebra $A[M]$ for the Gauss topology. This is perfectoid by [PerfectPoly](../../LocalPerfectoid/Shared/PerfectPolyCompletion.lean). Evaluation at $r_0$ on basis monomials extends continuously to a map to $Y$, by uniform boundedness of $Y^\circ$. Let $H$ be its closed image, meaning the closure of its range. By Section 12 this is a perfectoid and hence Swan-seminormal subring.

Every map $C_b\to B$ extends continuously on the completions since integral elements map to integral elements with the same scalar parameter. The inverse image of $H$ in the completed source contains every power-bounded element with compatible roots. These elements generate the power-bounded subring topologically. Indeed every integral element is congruent to one of them modulo $p$. Iterating on the divided error gives approximations modulo $p^n$, which converge by uniformity and topological nilpotence of $p$. Multiplying by inverse powers of the parameter from $A$ now captures all elements of the completed source. Thus $H$ contains the images of the generators. The lifting property into $H$ and uniqueness in $Y$ show it contains the image of $B$, so $H=Y$.

For a Swan-seminormal $B$, a monic equation for $b$ split in a perfectoid group cover furnishes $C_b$. Take the seminormalization of the monic equation and extend evaluation into $B$. Its perfectoid uniform completion follows by Section 16. With $p$ invertible we may therefore take any family of generators whose individual equations split in ordinary solvable invariant algebras. [Family.lean](../../LocalPerfectoid/Questions/Q20/Family.lean) gives the concrete seminormalization theorem for arbitrary mixtures of positive radical equations and monic equations of degree at most four. The generating set may be infinite and there may be additional relations.

### Equivalent finite tests

The original [uniform-completion question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20) concerns the seminormalization of a finite algebra. At each fixed base and parameter this assertion is equivalent to testing just the concrete seminormalizations of $A[X]/(F)$ for monic $F$. The forward implication uses finiteness. Conversely for any integral Swan algebra $B$ take all elements as generators. Each has a monic equation and hence a map from its seminormalization. The preceding theorem yields the result for $B$ and in particular for the seminormalization of any finite algebra. Combining with Section 16 gives [finite_iff_symmetric](../../LocalPerfectoid/Questions/Q20/FiniteQuestion.lean). This equivalence also works with $p$-torsion.

## 18. Reducing uniform estimates to a Swan condition modulo the radical of p

Assume $p$ invertible in $A$. Here is a characteristic-$p$ version of
the remaining finite group problem. Let $S$ be integral perfectoid, let
$T$ be a Swan-seminormal commutative ring with an action of a fixed finite
group $G$ over $S$, and assume $S\hookrightarrow T$ identifies $S$ with
the invariants. Assume that $T$ embeds as an integrally closed subring
of a ring in which $p$ is a unit. Consider the assertion that
$$
                       T/\sqrt{pT}\quad\text{is Swan-seminormal.}
$$
For fixed $p,G$, proving this for all such $S,T$ is equivalent to proving
surjectivity of Frobenius on $T/pT$ for all of them
([Tail.specialCase_iff](../../LocalPerfectoid/Questions/Q20/SpecialCriterion.lean)). In particular it would suffice to establish
this Swan assertion for the symmetric groups, by `Tail.reduction`.
The assertion itself is still needed.

To see the equivalence, in any reduced characteristic-$p$ quotient, the
image of $S$ is perfect, and the quotient is integral over this image.
By the characteristic-$p$ integral theorem it is perfect if Swan.
Conversely perfectness gives Swan directly. Choose $a,b\geq 0$ with
$2a+3b=p$. When $x^3=y^2$, the $p$-th root of $x^a y^b$ has square
$x$ and cube $y$. Thus on one ring the reduced test gives, for each $x$,
some $y,m$ with $(x-y^p)^m\in pT$. The exponent could depend on $x$.

Now apply the same test with the diagonal $G$-action on the countable
products $S^{\mathbf N},T^{\mathbf N}$. The base remains integral
perfectoid by Tau Ceti's product theorem. Integrality of the products
follows from the finite action and the fixed-ring assertion, and the
remaining hypotheses pass coordinatewise. A single element of
$T^{\mathbf N}$ now gives a common exponent for the whole sequence.
In particular, choosing a sequence of counterexamples to every positive
precision would be impossible. Formally, the resulting power relation
makes Frobenius surjective on the quotient of $T^{\mathbf N}$ by the
radical of the ideal of sequences eventually in $pT$. The existing
`Tail.uniform` translates this into a fixed positive precision and
improves it to precision $p$ by scaled corrections.

For the original Tate problem take $S=A^\circ$ and $T$ its integral
closure in the extension. For a fixed injective extension with finite
group and base as fixed ring, [Tail.completion_iff_swan](../../LocalPerfectoid/Questions/Q20/TailSwan.lean) identifies
uniformity and perfectoid completion exactly with the Swan condition
on the latter reduced sequence quotient. The theorem
`Tail.symmetric_iff_swan` gives the corresponding equivalence for the
full question over the fixed $A$.

## 19. Fixed-point ideals, including nonsolvable actions

Write \(S=A^\circ\), \(T=B^+\) for the integral closure over \(S\), and
\(I_g=(x-gx:x\in T)\). Assume a finite group \(G\) of \(A\)-automorphisms
of the integral algebra \(B\) with fixed ring \(A\) embedded in \(B\).
Integral closedness of \(S\) in \(A\) gives \(T^G=S\). We use surjectivity
of Frobenius on \(S/p\).

**One-scale separation.** Suppose \(p\) is invertible in \(A\) and some
\(d\in\bigcap_{g\ne1} I_g\) satisfies \(d^{2p(|G|-1)}\mid p\) in \(T\).
Then the uniform completion is perfectoid. The group order may be divisible
by \(p\). No Swan hypothesis is needed here.

Indeed, call a function \(f:G\to T\) a weight if for every \(x\in T\) the sum
\(\sum_g f(g)^p gx\) is a \(p\)-th power modulo \(p\). The constant function
one is a weight by invariance of the trace. Weights are closed under addition
and multiplication by scalars and by functions \(g\mapsto gy\). Consequently,
for any \(s\ne1\) one can multiply a weight by a linear combination of
\(g\mapsto gy-sy\) whose value at the identity is \(d\). Doing this successively
gives a weight supported at the identity with value \(c=d^{|G|-1}\). Hence
\(c^p x\) is a \(p\)-th power modulo \(p\). Since \(c^{2p}\mid p\), also
\(c^p t_1\mid p\) by integral closedness and \(t_1^2\mid p\), using the
precision parameters of the preceding sections. Division and change of
precision now give all roots modulo \(p\).

This is [Separation.perfectoid](../../LocalPerfectoid/Questions/Q20/SeparatedAction.lean), using `Selector`.
For Swan \(B\) it suffices that the quotient by a solvable normal subgroup
satisfy the separation test on the intermediate fixed ring. The theorem
`Separation.solvable_kernel` first applies this result there and then uses
the solvable-group theorem after completion.

**An exact test in tame order.** When \(p\nmid |G|\), Frobenius on \(T/p\)
is surjective if and only if
\[
 I_g\subseteq (p,(y-gy)^p:y\in T)\qquad(g\in G).
\]
For \(p\) invertible in \(A\) this is equivalent to perfectoidness of the
uniform completion. The test only concerns the defining ideals of the fixed
loci. It does not require finding a common separating element.

To prove sufficiency let \(K=\{a:aT\bmod p\subseteq (T/p)^p\}\), an ideal.
For each subset \(U\subseteq G\) containing the identity prove by induction
on its size that \(J_U=\prod_{g\notin U}I_g\subseteq K\).
For \(s\in U\) one already has \(J_U I_s\subseteq K\) by removing \(s\),
or by \(I_1=0\). Set
\[
 f(g)=\prod_{s\notin U}(gy_s-sy_s),\qquad d=f(1).
\]
This weight vanishes off \(U\), and \(d\in J_U\). For each \(g\in U\) the
difference \(d^p x-f(g)^p gx\) lies in \(I_g\), so multiplying the weighted
trace by \(d^p\) gives \(|U|d^{2p}\in K\). For a subgroup \(U\), its order
is a unit. Otherwise a factor of \(d\) belongs to \(\sum_{s\in U}I_s\),
by failure of closure under products or inverses, since
\(I_{st}\subseteq I_s+I_t\) and \(I_{s^{-1}}=I_s\). This gives \(d^2\in K\).
In either case \(d^{2p}\in K\) for all choices of the \(y_s\). Iterating the
test twice shows that modulo \(p\) the ideal \(J_U\) is generated by the
\(d^{p^2}\). Since \(p^2\ge2p\), this proves the induction. Taking \(U=G\)
finishes the proof. Necessity follows by taking roots of the defining
differences.

The Lean proofs are in `DiffSpan`, `DiffTrace`, `DiffInduction` and
`DiffAction`, ending in [Separation.perfectoid_iff_differences](../../LocalPerfectoid/Questions/Q20/DiffAction.lean). The criterion
does not by itself prove the ideal containment for arbitrary Swan extensions.

## 20. Removing the restriction on the group order

Assume \(p\) invertible in \(A\). For **every** finite group as in Section 19,
including nonsolvable wild groups, the same fixed-point ideal test is
necessary and sufficient for perfectoidness of the uniform completion.
We work directly on \(T\) modulo \(p\), with no uniform bound on the number
of summands in expressions for elements of the fixed-point ideals.

Write \(|G|=p^a m\), with \(p\nmid m\), and use the compatible parameters
\(t_e\) of Section 19. Set
\[
 K_{e,n}=\{d\in T:\text{for every }x\in T,\
 d x\equiv y^{p^n}\pmod {t_e}\text{ for some }y\in T\}.
\]
These are \(G\)-stable ideals containing \(p\), increasing in \(e\) and
decreasing in \(n\). Three facts allow the earlier argument to work without
dividing by any stabilizer order.

1. Suppose \(gz-z\in K_{e,n+a}\) for every \(g\in G\). The polynomial
   \(\prod_g(1+(gz)X)\) has coefficients in \(S\), and in the quotient
   by \(K_{e,n+a}\) it becomes
   \((1+z^{p^a}X^{p^a})^m\). Its coefficient in degree \(p^a\) is
   \(m z^{p^a}\). Since \(m\) is a unit in \(S\), the class of
   \(z^{p^a}\) comes from \(S\). Both the lift from \(S\) and the
   error in \(K_{e,n+a}\) have \(p^{n+a}\)-th roots modulo \(t_e\).
   Thus \(z^{p^a}\equiv y^{p^{n+a}}\pmod {t_e}\). Since
   \(t_{e+a}^{p^a}=t_e\), integral closedness in the ring with \(p\)
   inverted implies \(z\equiv y^{p^n}\pmod {t_{e+a}}\).
2. Work modulo any invariant ideal \(K\). If \(H\) is a subgroup and
   \(dI_s\subseteq K\) for \(s\in H\), then
   \(d^2=d(sd)=(sd)^2\) in the quotient, by applying the hypothesis
   also to \(s^{-1}\). It follows that \(d^j x\) is \(H\)-fixed
   modulo \(K\) for every \(j\ge2\) and \(x\in T\). This argument
   works even in a nonreduced quotient.
3. For \(K=K_{e,n+a}\), \(n\ge1\), and \(q=p^n\), sum
   \(g(d^q x)\) over a system of representatives for \(G/H\) containing
   the identity. The result is \(G\)-fixed modulo \(K\) by the second
   fact. By the first it has a \(q\)-th root modulo \(t_{e+a}\). As
   in Section 19 we can weight this sum by \(f(g)^q\), replacing \(x\) by
   arbitrary multiples and using additivity of \(q\)-th powers in
   characteristic \(p\). For the cutoff of Section 19 with \(U=H\), \(d=f(1)\),
   this gives \(d^{2q}\in K_{e+a,n}\).

Prove \(J_U\subseteq K_{|U|a,n}\) for every \(n\ge1\), by induction on
\(|U|\). Removing a nonidentity element gives \(J_U I_s\subseteq K_{e,n+a}\)
for each \(s\in U\), with \(e=(|U|-1)a\). For a subgroup the preceding
argument gives \(d^{2q}\in K_{e+a,n}\). For any other subset,
\(d^2\in K_{e,n+a}\) as in Section 19. The fixed-point ideal test iterated
\(n+1\) times shows that \(J_U\) modulo \(p\) is generated by the
\(d^{p^{n+1}}\). As \(p^{n+1}\ge2q\), this proves the induction. Taking
\(U=G\) gives roots of every depth modulo the single parameter
\(t_{|G|a}\). The usual change of precision finishes the proof.

The Lean files are `WildStage`, `WildCoefficient`, `WildCosets`,
`WildInduction` and `WildCriterion`. The uniform estimate is
`Separation.Wild.bound` and the criterion is
[Separation.perfectoid_iff_fixed_ideals](../../LocalPerfectoid/Questions/Q20/WildCriterion.lean). This gives a reduction to the
individual fixed-point ideals, without proving their required generation
for all Swan algebras.

## 21. The fibre modulo p and an arbitrary pseudo-uniformizer

Let $A$ be a complete Hausdorff perfectoid Tate ring. Write $S=A^\circ$,
let $A\hookrightarrow B$ be an integral extension with an action of a
finite group $G$ over $A$, assume $B^G=A$, and let $T$ be the integral
closure of $S$ in $B$. Fix any pseudo-uniformizer $w$ of $A$ in $S$.
The uniform completion of $B$ is perfectoid if and only if
$$
 I_g\subseteq (p,w,(y-gy)^p:y\in T)\quad\text{for every }g\in G.
$$
This is [perfectoid_iff_fibre](../../LocalPerfectoid/Questions/Q20/FibreTest.lean).
It includes arbitrary $p$-torsion and requires no comparability between
the principal ideals of $p$ and $w$.

For necessity fix $g$ and write $J$ for the ideal on the right. Put
$K=J\cap g^{-1}J$. Both ideals contain $p,w$. By reflection from the
completion, Frobenius is surjective modulo $v^p$ for a pseudo-uniformizer
$v$ with $v^p\mid p$ in $S$. Since $w$ divides a power of $v$ in $S$, the
image of $v$ is nilpotent in $T/K$. Successive correction in this
characteristic-$p$ quotient gives a root of every $x$ modulo $K$. If $z$
is one, then $x-gx\equiv(z-gz)^p\equiv0\bmod J$. This also proves
necessity without a finiteness or fixed-ring hypothesis on the action.

For sufficiency take a pseudo-uniformizer with compatible roots
$\pi_i$, with $\pi_0^p\mid p$. Choose $n$ with $\pi_n\mid w$. Such an
$n$ exists since $\pi_0\mid w^{p^n}$ for large $n$, and $S$ is integrally
closed in $A$. Use $t_i=\pi_{n+i}$ in the induction of Section 20.
Each $t_i$ divides $p$ and its image in $B$ is a unit. These two facts
give the characteristic-$p$ quotients and the cancellation of powers
used in that argument. The ideal test now holds modulo $t_0$.
[Wild.bound_at](../../LocalPerfectoid/Questions/Q20/WildInduction.lean)
gives surjectivity to precision $t_{|G|a}$. The equality
$t_{|G|a}^{p^{|G|a}}=t_0$ gives the finite precision improvement to
$t_0=t_1^p$, which suffices for perfectoid uniform completion.

## 22. Reducing the fibre test to regular permutations

Fix a complete Hausdorff perfectoid Tate ring A and a pseudo-uniformizer
w in A°. The following reductions hold with arbitrary p-torsion. For a
finite group G acting on an eligible Swan extension B of A, write T for
the integral closure of A° in B. The one-operator test
`Separation.DifferenceAt p w B g` says that each difference x − gx lies
in the ideal generated by p, the image of w, and all (y − gy)ᵖ, with x,y
in T. Write `Separation.OperatorCase p w g` for this assertion universally
over all such B with the specified G-action, embedded A and fixed ring A.

For any ideal J of T containing p and w, let U(J) be the subgroup
of elements acting trivially modulo J. This makes sense without stability
of J under the action. Indeed, for g,h in U(J) the difference for gh
is the sum of differences for h at x and for g at hx. Write P(J) for the
ideal of elements with p-th power in J. The full fibre test is equivalent
to U(P(J)) ⊆ U(J) for every such J. To recover the test for g, specialize
J to the ideal generated by p, w and the p-th powers of the differences
for g.

It suffices to check this subgroup inclusion on elements of prime power
order, for all primes. If the order of g factors as coprime ab, then gᵃ
and gᵇ have orders b and a, and Bézout recovers g from these powers.
Since both U's are subgroups, one generator of each primary cyclic
subgroup suffices. Conjugation transports the test by changing J and
preserves the image of w. Thus one generator per conjugacy class of
nontrivial cyclic subgroups of prime power order suffices. See
`Separation.fibreTest_iff_prime_powers` and
`Separation.fibreTest_of_representatives` in `PrimeDifference`.
Combining with the finite-group criterion gives
`SwanObject.finite_iff_prime_powers` and
`SwanObject.finite_iff_cycle_types` in `PrimePermutation`.

There is a further reduction for the universal question. Suppose G
embeds in a finite group H via ρ. Given a G-algebra B as above,
coinduce B to the product C indexed by H/ρ(G). Choose representatives rᵢ
with r₁=1. The ith coordinate of h acting on a section is its value at
h⁻¹i acted on by the unique element of G mapping to rᵢ⁻¹ h r_{h⁻¹i}.
The cocycle relation gives the action law, and invariants are precisely
A. Thus C is integral over A. It satisfies Swan's square-cube condition
coordinatewise. Evaluation at the identity coset is equivariant for G.
The diagonal section ensures surjectivity on the integral closures of A°
as well, and both maps preserve w. The inclusion for ρ(g) on C descends
to g on B. No equivariance of the section is needed. This proves
`Separation.OperatorCase.of_embedding` in `OperatorEmbedding`, using
`Separation.Coinduce.product` in `Coinduce`.

Now embed the symmetric group on n letters into the permutation group on
its own n! elements by left translation. An element of prime power order k
has a k-cycle in the original group since its order is the least common
multiple of its cycle lengths. In particular k ≤ n. Its regular permutation
has exactly n!/k disjoint k-cycles and no fixed points, independently of
the original cycle type. Consequently the full finite question at A is
equivalent to a single universal operator test for each n and each prime
power k ≤ n, on one such permutation of n! letters. This equivalence is
[SwanObject.finite_iff_regular](../../LocalPerfectoid/Questions/Q20/RegularPermutation.lean). It still quantifies
over all eligible algebras with the larger symmetric-group action, and
leaves that operator test to prove.

## 23. Principal radical descent and critical values

Let $S$ be integral perfectoid and $T$ a Swan-seminormal $S$-algebra
integrally closed in an ambient algebra. Let $t_{i+1}^p=t_i$ in $S$
with $t_0\mid p$, and assume the image of $t_0$ in the ambient algebra
is a unit. If $\mathfrak q$ is a prime of $S$ containing $t_0$, every
$S$-linear map $\lambda:T\to S$ satisfies
$$
 d\in\mathfrak q,\qquad v\in\sqrt{dT}\quad\Longrightarrow\quad
 \lambda(v)\in\mathfrak q.
$$
This is [Content.principal_at](../../LocalPerfectoid/Questions/Q20/ScalarContent.lean).
The module may be infinite and $d$ may be a zero divisor. For $p$
invertible in the ambient ring, one can take $t_0$ associated to $p$
and test all primes over $p$ by `Content.principal`.

Take \(n>0\) with \(d\mid v^n\) and suppose \(\lambda(v)\notin\mathfrak q\).
If \(h\in\sqrt{dS}\) then \(h^n\in dS_{\mathfrak q}\). Indeed, given
\(s h^{k+1}\in dS\) with \(k\ge n\) and \(s\notin\mathfrak q\), put
\(u=(sh)^k v\) and \(m=(k+1)n\). Then \(d^{m+1}\mid u^m\) since
\(kn+k+1\ge m+1\). Swan division gives \(d\mid u\), so
\(s^k\lambda(v)h^k\in dS\). This reduces the exponent by one.

By iterating the radical approximation in Section 3, for any \(p^r\ge2n\)
there is \(h\in\sqrt{dS}\) with \(h^{p^r}\equiv d\bmod\sqrt{pS}\).
Consequently \(d\) belongs to \((d^2)+\sqrt{pS_{\mathfrak q}}\) locally,
hence to \(\sqrt{pS_{\mathfrak q}}\). After multiplying \(v\) by a scalar
outside \(\mathfrak q\), some power of it is divisible by \(p\).
Integral closedness makes the scaled element divisible by a sufficiently
deep \(t_e\), so its image under \(\lambda\) lies in \(\mathfrak q\),
a contradiction.

Now suppose the integral lattice has a presentation \(T=S[X]/(F)\) with
\(F\) monic of positive degree. If \(F'(a)\in\sqrt{F(a)S}\) then
\(F(a)\notin\mathfrak q\). Indeed, the class \(v\) of the polynomial
\((F(X)-F(a))/(X-a)\) satisfies
\(v(v-F'(a))\in F(a)T\). Its coefficient in degree \(\deg F-1\) in the
power basis is one, contradicting the principal test if
\(F(a)\in\mathfrak q\).

In particular, suppose \(F'=c\prod_i (X-a_i)\) with \(c\in S^\times\),
allowing repetitions. Each \(F(a_i)\) is a unit modulo \(t_0\), hence each
\(X-a_i\) is a unit in \(T/t_0\). The simple-root lifting calculation then
gives formal unramifiedness of \(T/t_0\) over \(S\). The image of Frobenius
contains the base image. The tensor-square argument of
`ScottishNine.epi_pow` shows that this Frobenius image is all of \(T/t_0\).

For a nonzero complete Hausdorff perfectoid Tate ring $A$ take
$S=A^\circ$ and $T=B^+$ in an integral Swan algebra $B$. Choose the
$t_i$ to be compatible pseudo-uniformizers. Then $t_0=t_1^p$ and
the preceding argument proves perfectoid uniform completion even with
$p$-torsion. The [theorem](../../LocalPerfectoid/Questions/Q20/ContentCompletion.lean)
requires the power basis on the integral closure. A monogenic
presentation of the generic algebra alone would not supply the required
integral coefficient functional.

## 24. Principal radical descent at every prime

Let $S$ be integral perfectoid at $p$ and let $T$ be **any** Swan-seminormal
$S$-algebra. For every $S$-linear functional $l:T\to S$ and $d\in S$,
$$
 l(\sqrt{dT})\subseteq\sqrt{dS}.
$$
There is no assumption on $p$-torsion, flatness, finiteness or integral closedness.
This is [Content.full](../../LocalPerfectoid/Questions/Q20/PrincipalDescent.lean).

At primes over $p$ use Section 23 with $t_0$ associated to $p$. One can drop
the ambient algebra in that argument. If $p\mid u^n$ for $n>0$, then
$t_{n+1}^{n+1}\mid u^n$, so Swan division itself gives $t_{n+1}\mid u$.
See [vertical](../../LocalPerfectoid/Questions/Q20/ScalarContent.lean).

Here is the remaining argument. Write $v^n\in dT$ with $n>0$ and $z=l(v)$.
Choose $L=p^s\ge 2n$ and write $r=L-1$. For $x\in S$ use the notation
$$
 x\in C(a,b)\quad\Longleftrightarrow\quad
 \exists j>0,\quad d^{aj+1}\mid x^{bj}.
$$
For $b>0$ this is an ideal. To see closure under addition, first enlarge
two witnesses to a common $j$. In an expansion to exponent $bjt$, every
term admits at least $t-1$ full blocks of length $bj$ from the two factors.
For $t=aj+2$ they give at least $ajt+1$ powers of $d$. This proves
[OrderCut.add](../../LocalPerfectoid/Questions/Q20/ContentOrder.lean).

Two estimates suffice. If $x\in C(a+1,b)$, $q\ge a$, $q>0$ and
$x^q\mid y^{q+1}$, then $y\in C(a,b)$ by raising the witness to the
$q$-th power. If $x\in C(rM,LM)$ with $M>0$ and $x^r\mid y^L$, then
$d\mid yz$. Indeed $d^{(rMj+1)r}\mid y^{L^2 Mj}$ for a witness $j$.
Thus $(yv)^{L^2 Mjn}$ is divisible by
$d^{(rMj+1)rn+L^2 Mj}$, whose exponent exceeds $L^2 Mjn$ since
$L\ge 2n$. Swan division and application of $l$ give the claim.
See [coefficient_divide](../../LocalPerfectoid/Questions/Q20/ContentDivide.lean).

Fix the desired precision $m$. Put $i=Lm$, $M=i+1$, $\tau=t_i$ and
$\alpha=t_s$, so $\alpha^L$ is associated to $p$. Choose $q$ a positive
power of $p$ divisible by $L$ with $q\ge LM$. For $0\le j\le i$ maintain
$$
 \tau^j d z=dY_j+R_j z,\qquad
 Y_j\in C(1,2L),\qquad R_j\in C(LM-1-j,LM),\qquad
 (\alpha^j)^L\mid R_j.
$$
Start with $Y_0=0$ and $R_0=d$. Write $R_j=(\alpha^j)^L f$.
The sharp approximation supplies $h$ with $f\mid h^{q+1}$ and
$h^q\equiv\tau f\bmod p$. Set $H=\alpha^j h^{q/L}$,
$R_{j+1}=\tau R_j-H^L$. The required divisibility by $(\alpha^{j+1})^L$
follows. Since $R_j^q\mid(H^L)^{q+1}$, the first estimate gives the
new order for $H^L$ and then also for $R_{j+1}$. In particular
$H^L\in C(rM,LM)$. The second estimate with $y=H^r$ gives
$H^r z=dc$. Now take $Y_{j+1}=\tau Y_j+Hc$ and use $H\in C(1,2L)$.
This proves the [expansion](../../LocalPerfectoid/Questions/Q20/ContentExpansion.lean).

At the last step $R_i=(p^m)^L u$ and the second estimate with
$y=(p^m)^r u$ gives $R_i z=d p^m b$ for some $b$. Hence
$d(\tau^i z-Y_i-p^m b)=0$. Every annihilator of $d$ kills $v$ by
reducedness of $T$, hence also kills $z$. As $\tau^i\mid p$, write
$p=c\tau^i$ and get
$$
 p z^2\equiv c zY_i\pmod {p^m}.
$$
Moreover $d\mid Y_i^{2L}z$ by Swan division applied in $T$ to the witness
for $Y_i$, followed by $l$. Thus $(p z^2)^{2L}$ lies in the $p$-adic
closure of $dS$. Its square is in $dS$, which suffices at every prime
outside $p$. See [coefficient_approx](../../LocalPerfectoid/Questions/Q20/ContentApprox.lean).

Let $S$ be complete and separated for the $I$-adic topology. The square of the closure of any finitely generated ideal $J$ is contained in $J$, so both ideals have the same radical. For a principal ideal $(d)$ the proof of the elementwise assertion is especially short. If $d y_n$ approaches $x$ modulo $I^n$, the sequence $d y_n^2$ is Cauchy by factoring the difference of two squares. Its limit $z$ satisfies $d z=x^2$.

For the product statement, write $J$ as the image of a linear functional $l:M\to S$ on a finite free module. If $l(a_n)$ and $l(b_n)$ approximate $x$ and $y$ modulo $I^n$, put $u_n=b_{n+1}-b_n$. Then
$$
  (x-l(a_n))u_n+l(u_n)a_n\in I^n M
$$
maps to $x(l(b_{n+1})-l(b_n))$. Adding the convergent series of these terms to $x b_0$ gives a lift of $xy$. The same proof works for any precomplete $M$.

## 25. Principal radical descent detects étaleness

Let S be a ring with perfect residue fields and T a finite projective
commutative S-algebra. Suppose that for every prime q of S, d in q and
v in the radical of dT, every S-linear functional on T takes v into q.
Then S → T is finite étale. There is no rank-constancy or Noetherian
hypothesis. The Lean statement is `ScottishTwenty.Content.Full.etale`.

First suppose q is minimal over (d). The fibre T ⊗ κ(q) is reduced.
Indeed, a nilpotent in this fibre becomes the class of some v in T after
multiplication by an element outside q. If the class of vⁿ is zero, then
every S-linear functional takes vⁿ into q, by base change. Projectivity
expresses vⁿ as a finite sum of elements of T with such coefficients.
In S localized at q, every coefficient lies in the radical of (d), since
q is minimal over (d). Clearing denominators in this finite sum gives
s outside q with s vⁿ in the radical of dT. It follows that s v belongs
to the same radical. Principal descent puts all the coordinates of s v
in q. Thus all the coordinates of v lie in q, so v has zero image in
the fibre. Here coordinates refer to a splitting of T as a summand of a
free module. Only finitely many terms are needed for each element, and
this argument even works for projective algebras without finiteness.

For a finite free algebra, a nonunit trace discriminant D would have a
prime minimal over it. At that prime the fibre is reduced and finite over
a perfect field, hence étale. Its discriminant therefore cannot vanish.
For a finite projective algebra and an arbitrary prime q, choose a basis
after localizing S at q. Write the discriminant of this local basis as d/s
with s outside q. If it vanishes at q, choose r contained in q and minimal
over (d). Since κ(r) is an algebra over the localization at q, base change
of that same basis computes the discriminant of the fibre at r. It
vanishes there as well, contradicting the preceding reduced-fibre argument.
All fibres are therefore étale. Finite presentation and flatness give
étaleness over S.

For integral perfectoid S every algebraic residue field is perfect.
Where p vanishes, Frobenius surjectivity modulo p gives roots in the
image of S and hence in its fraction field. Otherwise the scalar map
from the p-adic integers extends to the p-adic numbers in the residue
field, which therefore has characteristic zero. Thus
`ScottishTwenty.Content.etale_projective` applies to the integral lattice,
without inverting p on S. This application of the integral theorem uses a finite projective
lattice. Section 26 treats projectivity over the Tate base directly.

The converse also holds. For every étale algebra, the fibre over q is
reduced. Hence any element in the radical of qT has zero image in that
fibre. Applying the scalar functionals after base change gives the
required containment in q, even for the radical of qT itself.
`ScottishTwenty.Content.full_iff_etale` gives the equivalence over any
base with perfect residue fields for finite projective algebras.

Consequently [Content.swan_etale](../../LocalPerfectoid/Questions/Q20/PrincipalDescent.lean)
proves that every finite projective Swan algebra over an integral
perfectoid ring is étale. For $S=A^\circ$, $T=B^+$, the Swan condition
on $B$ passes to $T$ by integrality. If $T$ is finite projective over
$S$, apply this theorem. The Frobenius image in $T/pT$ contains the
image of $S$. The tensor-square argument of Section 23 for finite
unramified maps gives surjectivity. Thus the uniform completion of
$B$ is perfectoid by [perfectoid_projective](../../LocalPerfectoid/Questions/Q20/ProjectiveSwan.lean).
This includes all monic integral presentations $T=S[X]/(F)$ and
removes the restriction on the derivative in Section 23.

## 26. Principal radical descent over the Tate ring

Let $A$ be a complete Hausdorff perfectoid Tate ring, $S=A^\circ$ and
$B$ any Swan-seminormal $A$-algebra. For every $A$-linear map $l:B\to A$,
$$
  l(\sqrt{dB})\subseteq\sqrt{dA}\qquad(d\in A).
$$
This is [full_tate](../../LocalPerfectoid/Questions/Q20/TateDescent.lean).
There is no topology on $B$. The issue in applying Section 24 is that a
scalar functional need not carry the integral closure into $S$.

Fix $d\mid v^n$ in $B$ with $n>0$ and a prime $\mathfrak q$ containing $d$.
At a prime over $p$ the argument of Section 23 runs in $A$.
For the approximation of $d$ choose a unit $u$ with $du^{p^r}\in S$.
Apply integral radical approximation to this product and divide the
approximant by $u$. This gives $h\in\sqrt{dA}$ with
$h^{p^r}\equiv d\bmod\sqrt{pA}$. If $l(v)$ were outside the prime,
the bounded exponent argument would force $sd\in\sqrt{pA}$ for some
$s\notin\mathfrak q$. A positive power of $sv$ would be divisible by $p$,
so Swan division by a sufficiently deep root of a unit multiple of $p$
would put $sl(v)$ in the prime. See
[vertical_tate](../../LocalPerfectoid/Questions/Q20/TateVertical.lean).

Now take $p\notin\mathfrak q$ and multiply $d$ by a unit so that $d\in S$.
Put $t+3=p^s\ge 3n$ and $r=t+2$. We will find **one unit** $u$ in $A$
such that $z=ul(v)\in S$ satisfies the following divisibility for all
$M>0$ and $x,y\in S$,
$$
 \operatorname{OrderCut}_d(rM,(r+1)M,x),\quad x^r\mid y^{r+1}
 \quad\Longrightarrow\quad d\mid yz\quad\text{in }S.
$$
Here $\operatorname{OrderCut}_d(a,b,x)$ means that
$d^{am+1}\mid x^{bm}$ for some $m>0$. Absorb $M$ into the witness
and apply the order estimate of Section 24. It suffices to treat all
$y\in S$ satisfying $\operatorname{OrderCut}_d(t+1,t+3,y)$.

### Closed divisibility estimates for null families

Write \(S=A^\circ\) for a complete Hausdorff perfectoid Tate ring \(A\).
If \(D z_j\to x\) for a net of \(z_j\in S\), then
\(D^n\mid x^{n+1}\) in \(A\) for every \(n\).
Indeed the difference of two terms \(D z_j^{n+1}\) is the difference
\(D z_j-D z_k\) multiplied by an element of \(S\). Uniformity makes
this a Cauchy net. Multiplying its limit by \(D^n\) gives the assertion.

For \(d\in S\), suppose each \(y_i\in S\) has strict order greater
than \((a+1)/b\) relative to \(d\), with \(b>0\). Given a null
family \((c_i)\) in \(A\), clear denominators by a common unit
\(e\in A^\times\). Each finite partial sum \(s\) of \(e c_i y_i\)
has the same strict order. Swan division in \(S\) yields
\(d^{a+1}\mid s^b\). Indeed a witness
\(d^{(a+1)k+1}\mid s^{bk}\) raised to the power \(a+1\) supplies
the extra full power of \(d^{a+1}\) needed for division. Apply the net
estimate with \(D=d^{a+1}\) and \(n=a+1\), then remove the common
unit. This gives
\[
 d^{a(a+2)+1}\mid \left(\sum_i c_i y_i\right)^{b(a+2)}
\]
in \(A\). The exponent depends only on \(a,b\). Neither regularity
of \(d\) nor closedness of its principal ideal is assumed.

### A uniform denominator via the open mapping theorem

Index those $y$ by a discrete set $I$. For any null family $c\in c_0(I,A)$
the sum $x=\sum_i c_i y_i$ has $\operatorname{OrderCut}_d(t,t+3,x)$ in $A$
by [order_series](../../LocalPerfectoid/Questions/Q20/OrderSeries.lean).
For a witness $m$ set $k=(t+3)m$. Then
$$
 d^{kn+1}\mid d^{(tm+1)n+k}\mid (xv)^{kn}
$$
since $3n\le t+3$. Swan division gives $d\mid xv$ in $B$ and consequently
$d\mid xl(v)$ in $A$. Consider the closed submodule
$$
 E=\{(c,b)\in c_0(I,A)\times A: db=l(v)\sum_i c_i y_i\}.
$$
Projection to $c_0(I,A)$ is surjective by the calculation above. By open
mapping the image of the open set $b\in S$ in $E$ contains every
$w^N e_i$ for one $N$, where $w$ is a pseudo-uniformizer. Hence
$d b_i=w^N l(v)y_i$ with $b_i\in S$. Further scaling by a common power
of $w$ makes $w^N l(v)$ integral as well. This proves the assertion about
$z$ in [tate_bound](../../LocalPerfectoid/Questions/Q20/TateBound.lean).
The projection need not be injective.

Finally $da=db$ implies $(a-b)v=0$ by reducedness and $d\mid v^n$,
so $za=zb$. This cancellation and the uniform divisibility are exactly
the two inputs of [approximate](../../LocalPerfectoid/Questions/Q20/ContentApprox.lean).
As in Section 24 we get $d\mid ((p z^2)^{2(r+1)})^2$ in $S$. Returning
to $A$ gives $l(v)\in\mathfrak q$, since $p$ and $u$ are outside the prime.

All algebraic residue fields of $A$ are perfect. Section 25 now proves
[swan_etale_tate](../../LocalPerfectoid/Questions/Q20/TateDescent.lean)
when $B$ is finite projective over $A$. This proves étaleness directly
over $A$. The perfectoid uniform completion result of Section 25 still
uses the hypothesis on the integral closure. The general finite
seminormalization problem of Section 22 remains open.

## 27. Characterizing finite étale algebras

For $A$ integral perfectoid or a complete Hausdorff perfectoid Tate ring,
and $B$ a finite commutative $A$-algebra, Lean proves
$$
 B\text{ is étale over }A
 \quad\Longleftrightarrow\quad
 B\text{ is projective over }A\ \text{and Swan-seminormal}.
$$
The [two equivalences](../../LocalPerfectoid/Questions/Q20/SwanCriterion.lean)
allow $p$-torsion. Sections 24–26 prove the implication from right to left.

### Ascent of the square and cube condition

Let $A$ now be any Swan-seminormal ring and $B$ finite étale over $A$.
We prove [etale_swan](../../LocalPerfectoid/Questions/Q20/RootDescent.lean)
without any restriction on the residue fields. Suppose $a^3=b^2$ in $B$.

Take $K=\prod_{\mathfrak q\in\operatorname{Spec}A}\kappa(\mathfrak q)$.
The map $A\to K$ is injective since $A$ is reduced. Finite projectivity
of $B$ gives an isomorphism from $K\otimes_A B$ to the product of the
fibres, by expanding in a finite dual basis. Each fibre is a finite
product of fields. Coordinatewise take $b/a$ if $a\ne0$ and zero otherwise.
This gives [a root](../../LocalPerfectoid/Questions/Q20/FibreRoots.lean)
$z$ with $z^2=1\otimes a$ and $z^3=1\otimes b$.

Put $R$ equal to the integral closure of $A$ in $K$. The square relation
makes $z$ integral over $B$. Mathlib's
`TensorProduct.toIntegralClosure_bijective_of_smooth`
identifies the integral closure of $B$ in $K\otimes_A B$ with
$R\otimes_A B$. Flatness keeps the two equations valid on
[lifting](../../LocalPerfectoid/Questions/Q20/IntegralLift.lean) $z$.

For each $A$-linear $l:B\to A$ write $L$ for its extension to $R$.
For any prime $\mathfrak q$ of $A$ there are $s\notin\mathfrak q$ and
$Q\in A[X]$ with
$$
 sz+1\otimes bQ(a)\in\sqrt{\mathfrak q(R\otimes_A B)}.
$$
Indeed, reduce a monic equation for $a$ modulo $\mathfrak q$ and factor
off the largest power of $X$. Lift the remaining polynomial to $s+XQ(X)$.
Over each prime above $\mathfrak q$, either $a$ vanishes and so does $z$,
or $s+aQ(a)$ vanishes. This is the calculation in
[recover](../../LocalPerfectoid/Questions/Q20/SwanFibre.lean).

For every prime $P$ of $R$ containing $\mathfrak qR$, the fibre of
$R\otimes_A B$ over $P$ is reduced. Applying $L$ after passing to that
fibre gives $sL(z)+l(bQ(a))\in P$. Thus this scalar belongs to
$\sqrt{\mathfrak qR}$. The [integral descent theorem](../../LocalPerfectoid/Questions/Q20/TwentyDescentSwan.lean)
applied to the inclusion $A\subseteq R$ shows $L(z)\in A$. A dual basis
now expresses $z$ as the image of some $y\in B$. The injection
$B\to R\otimes_A B$ gives $y^2=a$ and $y^3=b$.

### The integral base with torsion

For an integral perfectoid $A$ choose $\pi$ with $\pi^p$ associated to
$p$. If $p$ is regular, $A[1/\pi]$ is a complete Hausdorff perfectoid
Tate ring. Its [Swan property](../../LocalPerfectoid/Questions/Q20/SwanLimit.lean)
gives the root $z$. Since $z^2,z^3\in A$, all powers of exponent at least
two lie in $A$. In particular $z^p\in A$ and $p$-root closedness in the
localization gives $z\in A$. See [swan_generic](../../LocalPerfectoid/Questions/Q20/SwanGeneric.lean).

For general $A$ put $A_0=A/A[\pi^\infty]$. Tau Ceti's torsion decomposition
identifies $A$ with
$$
 A_0\times_{(A_0/\pi)_{\mathrm{red}}}(A/\pi)_{\mathrm{red}}.
$$
Here $A_0$ is integral perfectoid with $p$ regular. The other factor is
perfect of characteristic $p$ when nonzero. The two roots agree on the
reduced overlap by the identity
$(x-y)^3=4(x^3-y^3)-3(x+y)(x^2-y^2)$, which works also for $p=2,3$.
This proves [swan_glue](../../LocalPerfectoid/Questions/Q20/SwanGlueIntegral.lean).
Finite étale ascent of the Swan condition now gives the other direction
of both equivalences.

### Consequences for uniform completion

Let $A$ be a complete Hausdorff perfectoid Tate ring, $S=A^\circ$ and
$B$ an integral $A$-algebra. It suffices to give a finite projective
Swan $S$-algebra $C$ and an $S$-algebra isomorphism
$C\otimes_S A\simeq B$. Indeed $C$ is étale. Since $S$ is integrally
closed in $A$, smooth base change of integral closure shows that every
element of $B$ integral over $S$ comes from $C$. Surjectivity of
Frobenius modulo $p$ on $C$ passes to that image. This proves
[perfectoid_of_swan_model](../../LocalPerfectoid/Questions/Q20/SwanCriterion.lean)
without requiring a separate calculation of the integral closure.

If $B$ is finite projective and Swan-seminormal only over $A$, the
equivalence above gives finite étaleness. Give $B$ its natural module
topology. For finite étale algebras it is complete, Hausdorff and uniform.
The integral closure of $S$ is a ring of integral elements for this
topology. The [comparison](../../LocalPerfectoid/Questions/Q20/EtaleBridge.lean)
proves that perfectoidness for this topology and perfectoidness of
the uniform completion are equivalent.

This settles the **finite projective Swan case mathematically**.
Apply [Scholze, *Étale cohomology of diamonds*, Theorem 6.1(i)](https://arxiv.org/pdf/1709.07343#page=26)
to the finite étale $A$-algebra $B$. It gives perfectoidness in the
module topology, so the comparison gives perfectoid uniform completion.
The theorem uses the perfectoid Tate ring hypothesis of Definition 3.1
and requires no perfectoid field of scalars. The appeal to almost purity
in this last paragraph is external to the Lean proof. The general question
also allows seminormalizations which need not be finite projective.

## 28. Removing the scalar without cancelling p

Let $S$ be any integral perfectoid ring. Choose compatible roots $t_i$
with $t_0$ associated to $p$ and $t_{i+1}^p=t_i$. For every $f\in S$
and every $q=p^k$, including $k=0$, there exists $h\in S$ with
\[
             f\mid h^{q+1},\qquad h^q\equiv f\pmod {t_1}.
\]
This is `Fourier.Deep.unscaled`. The modulus is important. We give up
precision from $p$ to $t_1$ to remove the scalar on $f$.

First take $k>0$ and put $e=k+3$. The scaled approximation
`Fourier.Deep.sharp` gives $H$ with $f\mid H^{q+1}$ and
$H^q\equiv t_e f\bmod p$. Choose $a$ with $a^q\equiv f\bmod p$.
The iterated Frobenius criterion in an integral perfectoid ring gives
$t_i\mid z$ exactly when $p\mid z^{p^i}$. Hence
$t_k\mid H-t_{e+k}a$. Since $t_{e+k}t_{k+1}\mid t_k$ we can write
$H=t_{e+k}x$ with $x\equiv a\bmod t_{k+1}$. Raising to the power $q$
modulo $t_1$ gives $x^q\equiv f\bmod t_1$.

Set $v=t_e^2$. Since $t_{e+k}^{q+1}=t_e t_{e+k}$ divides $v$,
write $v x^{q+1}=fu$. Then
\[
             x^q(u-vx)=(x^q-f)u.
\]
Thus $t_1\mid (x(u-vx))^q$. Taking the $p$-th power and using the
same Frobenius criterion gives $t_{k+1}\mid x(u-vx)$. As $p^2\ge4$,
$v^2\mid t_{k+1}$. Write $x(u-vx)=v^2 b$. The error
\[
              E=x^{q+2}-f(x^2+vb)
\]
satisfies $vE=0$ by the two exact equalities. It also belongs to $(v)$
since $v\mid t_1\mid x^q-f$. Thus $E^2=0$ and reducedness gives $E=0$.
This is the algebraic step `remove_loss`. Finally apply this construction
at depth $k+1$ and take $h=x^p$. The inequality $pq+2\le p(q+1)$
gives the required divisibility, also when $p=2$.

### Tame cyclic actions

For $m>0$ prime to $p$, let $j:S\to T$ be any map to a Swan-seminormal
ring and $b^m=j(f)$. The tame division calculation `fraction_at`
works modulo any element, so we can use $j(t_1)$ and the approximation
above with scalar one. Raising the resulting error to the $p$-th power
gives $p\mid(b-y^p)^N$ for an exponent $N$ depending only on $m,p$.
The proof of `radical_precision` chooses that exponent before $j,b,f$.

Now let $A$ be a complete Hausdorff perfectoid Tate ring, and $B$ an
integral Swan-seminormal extension with cyclic action of period dividing
$m$ and invariants $A$. Put $T$ equal to the integral closure of
$A^\circ$ in $B$. Take a compatible tower of pseudo-uniformizers $\pi_i$
in $A^\circ$ with $\pi_0^p\mid p$. Write $d$ for the image of $\pi_0$.
Use the same orbit coordinates and trace as in the tame calculation,
over the integral perfectoid ring $A^\circ[X]/(X^m-1)$. In the character
extension, divisibility of the image of $z\in T$ by $p$ implies
$d\mid z$ in $T$. Indeed $z/d$ exists in $B$ and becomes integral
in the product of algebraic closures of the residue fields of $B$.
This product contains $B$ injectively by reducedness. This is
`characters_at`. The trace congruence now gives, uniformly in $b\in T$,
\[
                    d\mid (b-c^p)^{p^N}
\]
for some $c\in T$. Since $\pi_N$ is a unit in $B$ with
$\pi_N^{p^N}=\pi_0$, integral closedness gives $\pi_N\mid b-c^p$ in $T$.
Changing precision gives Frobenius surjectivity modulo $\pi_0$, enough
for perfectoid uniform completion. The theorem `Tame.perfectoid_tame_any`
has no assumption on the image of $p$ in $A$. The argument still uses
the cyclic action and the prime-to-$p$ hypothesis on its period.

## 29. Solvable groups of invertible order and small finite algebras

Let $A$ be a complete Hausdorff perfectoid Tate ring. A finite solvable
group $G$ acts on an integral Swan-seminormal extension $B$ with $B^G=A$.
If $|G|$ is invertible in $A$, the uniform completion of $B$ is perfectoid.
The Lean theorem is `Solvable.perfectoid_order`.

In the induction of Section 15 one needs inverses in three places.

* In passing to invariants on completions and forming equivariant
  envelopes one divides by the order of the acting group. For a normal
  subgroup $H$, the orders of $H$ and $G/H$ divide $|G|$.
  Their images remain units in the intermediate Tate algebras.
* For the change of base from $A$ to the completed intermediate ring
  $K$, the two integral closures in the final algebra coincide by
  transitivity of integrality. Choose $r$ in $A^\circ$ with $r^p\mid p$
  from a compatible tower of pseudo-uniformizers. Its image in $K$ is
  again a pseudo-uniformizer. Test Frobenius modulo $r^p$ for both
  lattices. They give the same divisibility statement in the underlying
  algebra by the scalar tower identity. This proves `Solvable.tower_any`
  without dividing by $p$.
* In the prime cyclic case of order $\ell$, if $\ell=p$ then $p$ is
  invertible by hypothesis and the earlier wild argument applies. If
  $\ell\ne p$, use Section 28. The trivial group uses period one.

The proof permits arbitrary stabilizers and does not require
separatedness upstairs. The same change gives `Solvable.target_order`
for ordinary splitting algebras, including nonreduced ones.

### Generators satisfying different equations

Suppose $D$ is generated as an $A$-algebra by elements satisfying
equations of one of the following two kinds, independently for each
generator.

* An equation $X^m-a=0$ with $m>0$ prime to $p$.
* A monic equation of degree $n\le4$ with $n!$ a unit of $A$.

Then the uniform completion of its Swan seminormalization is perfectoid.
Arbitrary further relations are allowed. For the first case apply
the moment decomposition of Section 14. It only needs the characters,
so the auxiliary character extension can be taken with parameter one.
The unscaled estimate of Section 28 applies to the individual moments
and the common exponent permits summation modulo $p$. Reflection
to the integral closure and change of precision use the regular
pseudo-uniformizer there. In the second case split the equation in the
ordered-root cover. Its symmetric group is solvable of order $n!$, so
the preceding construction furnishes a perfectoid splitting cover.
In both cases lift from the seminormalization of the separate monic
equation to the Swan target and apply the image theorem of Section 17.
See `SwanObject.tame_family` and `perfectoid_small_family`.

In particular, let $D$ be any finite $A$-algebra requiring $d\le4$
generators as an $A$-module and assume $d!$ is a unit in $A$. For each
$x\in D$ apply Cayley–Hamilton for finite modules to multiplication by
$x$. The resulting monic polynomial of degree $d$ annihilates $x$,
as is seen by evaluating the endomorphism at $1$. Apply the family
theorem with all elements as generators. This is `SwanObject.four_generators`.
The unit condition holds for $d<p$ because all prime-to-$p$ integers
are units already in $A^\circ$. No flatness or reducedness of $D$ is
needed. General nonsolvable groups and the remaining wild case for
bases with noninvertible $p$ are outside this argument.

## 30. Quadratic algebras at every prime

### Wild involutions at two, including arbitrary 2-torsion

Let S be integral perfectoid at 2 and T a Swan-seminormal S-algebra.
Assume an involution g fixes S and every fixed element of T comes from S.
There is one integer N such that for every x in T some y in T satisfies

\[
                          2\mid (x-y^2)^{2^N}.
\]

We do not require 2 to be regular or T to be integrally closed in any
larger ring.

**Vertical lifting.** Write \(w=t_2\), so \(w^2=t_1\) and \(w^4\) is
associated to 2. If \(x^2+4c\) belongs to a radical ideal \(J\) in S,
then \(x\in 2S+J\). Indeed write \(x\equiv w^n b\bmod J\) for
\(0\le n<4\), starting with \(b=x\), and \(2=w^{n+1}z\). Set
\(f=b^2+w^2 z^2c\), so \(w^{2n}f\in J\). The unscaled approximation
provides \(h\) with \(f\mid h^3\) and \(h^2\equiv f\bmod w^2\).
Consequently \(w^n h\in J\) and \(w^2\mid b^2-h^2\). This last condition
implies \(w\mid b-h\) by fourth power detection modulo 2. Replace b by
a quotient of \(b-h\) by w. Four steps suffice.

Apply this with \(t=x+gx,\ c=-xgx,\ f=t^2+4c=(x-gx)^2\), lifting t,c
to S, and \(J=\sqrt{fS}\). Take \(b\in S\) with \(t-2b\in J\).
Then \(4u\in J\) for \(u=b^2+c\). Apply unscaled approximation once
more to take \(h\) with \(u\mid h^3,\ w^2\mid h^2-u\). Thus \(2h\in J\).
For \(a=b+h\), we have \(t-2a\in J\), and both \(4(a^2+c)\in J\) and
\(w^2\mid a^2+c\). Hence \((a^2+c)^5\in J\) and \(a^2+c\in J\).
The identity \((x-a)^2=(t-2a)x+a^2+c\) now yields
\(f\mid(x-a)^m\) in T for some positive m. In fact this m can be
chosen uniformly in all quadratic equations over S, by applying the
same argument to countable products of S and T. The product of copies
of S remains integral perfectoid.

**Improving differences.** Fix \(q=2^k>2\) with \(q\ge 2m\). Choose H
in S by unscaled approximation with \(f\mid H^{q+1}\) and
\(w^2\mid H^q-f\). Put \(n=m(q+1)\). The two exact divisibilities give

\[
            f^{n+1}\mid ((x-a)H^{q-1})^n
\]

since \(q+1+(q-1)m\ge n+1\). Swan division in T gives a y satisfying
\(fy=(x-a)H^{q-1}\) and \(f\mid y^n\). In **any** reduced characteristic
two image, put \(d=x-gx,\ e=y-gy\). Then \(H^q=d^2\) and
\(d^2 e=dH^{q-1}\), so \(e^q=d^{q-2}\). In cancelling powers of d one
uses \(f\mid y^n\) and \(f\mid(gy)^n\) to see that both sides annihilate
the annihilator of d. No domain or nonzerodivisor assumption enters.

Iterate q times, obtaining \(z\in T\) with
\((z-gz)^Q=d^r\) in the reduced image, where \(Q=q^q\) and
\(r=(q-2)^q\). We have \(2r\le Q\) by the binomial inequality.
Here d is the image of the scalar \(t\), so choose a scalar b with
\(b^Q=d\) in this image. Then \(u=b^{Q-2r}\) satisfies
\(u(z-gz)^2=d\) by injectivity of Frobenius. It follows that
\(x-uz^2\) and its conjugate have equal images. Such an element has
scalar image, since its square is the image of its norm and the image
of S is perfect. Taking scalar square roots now exhibits the image of
x as a square in the image of T.

**Uniformity.** Apply the entire argument to countable products, using
the reduction of the product modulo the radical of (2). A sequence
of counterexamples to every N would have a square root there, giving
a common exponent for all its entries. This proves the stated bound.
For a complete Hausdorff perfectoid Tate base A take \(S=A^\circ\)
and T its integral closure in an integral Swan extension B with
involution and fixed ring A. The compatible pseudo-uniformizer tower
and change of precision convert the uniform bound into perfectoid
uniform completion by Tame.completion_of_bound. The formal theorem
is ScottishTwenty.Involution.perfectoid_two.

### The single-root algebra

Let \(F=X^2+tX+c\) be monic over the complete Hausdorff perfectoid
Tate ring A. Put \(R=A[X]/F\), let r denote its tautological root and
let \(P=R^{\mathrm{sn}}\) be the Swan object. The reflection \(r\mapsto
-t-r\) induces an involution of R. It extends uniquely to P by the
universal property, and that same uniqueness shows its square is the
identity. We do not need an averaging operator on the completion.

The map from A to P is injective because A embeds into R by monicity,
the kernel of the map from R to P is nil, and A is reduced. The fixed
ring in P equals A. Indeed, any two maps from R into a field above the
same map from A differ at most by the reflection. Subtracting the two
quadratic relations gives the product of the difference of the roots
and their sum plus t. The same alternative persists on P by uniqueness
into reduced targets. Thus every fixed element has the same image at
all geometric points in each fibre. The geometric descent theorem
applies since A is Swan seminormal and its algebraic residue fields
are perfect. This is Quadratic.action, including repeated roots and
primes containing 2.

At the prime 2 apply Involution.perfectoid_two to P. At every other
prime use tame cyclic descent. For any root of F in a Swan target B
the map from R to B extends to P, so the chosen root lies in the
image of an integral algebra with perfectoid uniform completion.
This is Image.from_quadratic. The image theorem of Section 17
applies independently to each generator, allowing any further
relations. Finally, Cayley–Hamilton for the multiplication operators
on an algebra generated by two elements as an A-module supplies the
required monic equations, even without projectivity. See
SwanObject.two_generators.

## 31. Solvable groups and four generators without restrictions on torsion

[The solvable-group theorem](../../LocalPerfectoid/Questions/Q20/SolvableAny.lean) holds for every prime with arbitrary torsion. If a finite solvable group acts on an integral Swan-seminormal extension with fixed ring the embedded perfectoid Tate base, the specified uniform completion is perfectoid. [The target theorem](../../LocalPerfectoid/Questions/Q20/TargetAny.lean) constructs a perfectoid splitting target even for nonreduced invariant algebras. The proofs use [wild prime actions](../../LocalPerfectoid/Questions/Q20/PrimeCase.lean), [equivariant Swan enlargement](../../LocalPerfectoid/Questions/Q20/EnlargeAny.lean) and [completion of invariants](../../LocalPerfectoid/Questions/Q20/OrbitClosed.lean) without division by a group order.

Consequently [SwanObject.family_any](../../LocalPerfectoid/Questions/Q20/RadicalFamily.lean) applies to any family of algebra generators, each satisfying either a monic equation of degree at most four or a positive power equation over the base. Further relations are unrestricted. [SwanObject.four_generators_any](../../LocalPerfectoid/Questions/Q20/QuarticAny.lean) handles every finite algebra generated by at most four elements **as a module**, with no factorial or flatness condition. These are theorems for the uniform completion of the actual Swan seminormalization. They include the wild primes 2 and 3. The arguments below with a unit hypothesis give earlier special cases.

### Wild prime actions in arbitrary characteristic

The Lean statements in ScottishTwenty.Vertical include prime_or_one,
prime_case and perfectoid. For a finite group of prime order acting on
an integral Swan algebra with fixed ring the given complete Hausdorff
perfectoid Tate base, the specified uniform completion is perfectoid.
The base embeds in the extension. No regularity, invertibility or
nonvanishing of p is required. This covers p = 2. There is no finite
generation requirement. There is a separate version for endomorphisms
of period dividing p.

Suppose S is integral perfectoid and contains ζ with ζ^p = 1, geometric
sum zero and v = 1−ζ satisfying v^(p−1) associated to p. Let T be a Swan
S-algebra with S-endomorphism g of period dividing p and fixed ring the
image of S. The theorem uniform_roots gives one N for all x in T such
that some y in T satisfies p | (x−y^p)^(p^N). Apply this with S the
power-bounded subring and T its integral closure in the extension.
The previously proved uniform-root criterion gives perfectoidness.

1. Write t=t₃ for the third compatible p-root of a unit multiple of p.
   Set e=p−1 and n=p²+p+1. Since en+1=p³, one has v^e=t^(en+1)u
   for a unit u. Swan division gives v=t^n r and r^e=tu. The latter
   follows by cancellation on the support of t, using the divisibility
   of a power of r by t. For w=t or r, Frobenius detection implies w
   divides x−y if w^(p²) divides x^(p²)−y^(p²). This uses that w
   divides t and t divides a power of w.
2. For a radical ideal J of S, suppose a^(p²)−v^(p²)c belongs to J.
   Then a belongs to vS+J. Peel off the preceding factors w one by
   one. If a≡u b modulo J and v=u w z, set f=b^(p²)−(wz)^(p²)c.
   Then u^(p²)f belongs to J. Fourier.Deep.unscaled supplies H with
   H^(p²)≡f modulo t₁ and f dividing H^(p²+1). Thus uH belongs to J
   and w divides b−H. This works even if u is a zero divisor.
3. Consequently in any reduced S-algebra, an element x with vx and
   x^p scalar is scalar. Step 2 applied to the kernel gives b scalar
   with v(x−b)=0. Then y=x−b is killed by p, and y^p is scalar.
   Apply the unscaled lemma at depth one to a lift of y^p to get a
   scalar H also killed by p, with p dividing (y^p−H^p)^p.
   Reducedness now gives y=H.
4. Call x affine if gx=ζx+a with a scalar. For d=gx−x, the element d^p
   is scalar. Modulo d the orbit norm equals x^p, so in the quotient
   by the radical of (d) both x^p and vx are scalar. Step 3 gives a
   scalar b with d dividing (x−b)^m. The exponent m>0 can be chosen
   uniformly by applying the same argument to a countable product
   of copies of S and T and diagonalizing against putative failures.
5. For q=p^k larger than p and 2mp, choose H scalar with d^p dividing
   H^(q+1) and H^q≡d^p modulo t₁. By Swan division choose y with
   d^p y=(x−b)H^(q−1) and d^p dividing y^(mp(q+1)). The latter
   controls the annihilator. By cancellation on the support of d,
   gy−ζy is fixed and hence y is affine. In any reduced characteristic p
   quotient write Δ=g−1. The identity d^p Δy=d H^(q−1) gives
   (Δy)^q=d^(q−p). Iteration gives (Δy)^Q=d^r for Q a p-power and
   Q/r arbitrarily large.
6. Work in the reduced characteristic p quotient of sequences used in
   Tail.Fibre. Its invariants have surjective Frobenius by the norm
   argument. For c with Δ²c=0, lift c^(p−1) to X and use the affine
   element z = ∑_{i<p} (∑_{k<p−i} ζ^k) g^i X. Direct summation gives
   gz=ζz+Tr(X), and in the quotient Δz=(p−1)! (Δc)^(p−1).
   For each 1≤m<p choose the iteration with Q≥(p−1)pmr. Then
   (Δy)^Q=((p−1)! (Δc)^(p−1))^r. Taking invariant Q-th roots of the
   remaining power of Δc and the inverse factorial gives a fixed w
   with w(Δy)^(pm)=Δc. This is the input to Orbit.surjective with
   multiplier one. Surjectivity on the sequence quotient gives the
   claimed uniform N by another diagonal argument.

To drop ζ, let (ℤ/p)ˣ act on the cyclotomic algebra. The geometric sums
are obtained by permuting the p exponents. Taking the trace after
multiplying by the distinguished root shows the invariants are exactly
the base. The result for solvable groups of invertible order gives an
invariant perfectoid extension E receiving that algebra. Its root is
power-bounded. To see the association with p, perform the binomial
calculation on the geometric sum in ℤ[X] before evaluating at ζ−1.
This avoids cancelling ζ−1 after specialization. The remaining factor
is a unit by the Jacobson radical criterion.

The theorem change_base descends the group problem for G through any
perfectoid invariant extension E of A with finite group H and topological
embedding A→E. The Swan seminormalization D of E ⊗_A B admits an H×G
action with invariants A and a G action with invariants E. Indeed two
maps into a field agreeing on the invariants are conjugate. If each
possible group element had a counterexample, label these finitely many
witnesses by distinct powers of an indeterminate. The orbit polynomial
of this labelled polynomial has invariant coefficients and contradicts
all the counterexamples at once. Apply this to each tensor factor, then
use the geometric fixed-ring criterion for the Swan algebra. Faithfulness
of E→D follows by extending residue homomorphisms to algebraically closed
fields using integrality. Perfectoidness over E transfers to the specified
completion over A by integrality on power-bounded subrings. The completed
H×G cover splits every orbit polynomial of B. The splitting descent
criterion gives perfectoidness for B. No flatness assumption occurs.

### Equivariant enlargement in arbitrary residue characteristic

Let $G$ act on $B$ and let $H$ be a finite subgroup whose fixed ring is
$K$. Assume $K$ is Swan-seminormal with perfect residue fields at every
prime. The canonical Swan object $E$ of $B$ suffices for enlargement.
Every $g$ induces a map $B\to E$ and hence a unique endomorphism of $E$.
Uniqueness gives the group law and compatibility with the original
action. The construction does not require the whole group to preserve
$K$.

For $z\in E^H$, compare two geometric points of $E$ over $K$. Their
restrictions to $B$ differ by some element of $H$ by the orbit polynomial
argument. The same holds on $E$ by uniqueness of extension to reduced
targets. Thus the points agree on $z$. Integral geometric descent over
$K$ gives $z\in K$. The map $B\to E$ is injective when $B$ is reduced.
This proves the enlargement step for every subgroup order, since all
algebraic residue fields of a perfectoid Tate ring are perfect.

### Recovering the invariants after completion

Suppose $B$ is dense in a reduced ring $D$ carrying the continuous action of $G$ and $K$ is a closed embedded perfectoid Tate subring. Suppose the images of the $G$-invariants in $B$ lie in $K$, and $G$ fixes $K$. The coefficients of the orbit polynomial of every $x\in D$ are continuous functions of $x$. They belong to $K$ by density, so $D$ is integral over $K$. If $x$ is fixed, this polynomial is $(T-x)^{|G|}$. Any two geometric points agreeing on $K$ therefore agree on $x$, even in a residue field where the group order vanishes. Geometric descent gives $x\in K$. There is no need for $K$ to act on $B$. That flexibility matters for the subgroup step.

For a normal subgroup $H$ first apply the quotient theorem to $B^H$. It is Swan by uniqueness of square and cube roots as a pair. Its perfectoid completion $K$ embeds as a closed subring of the completion $D$ of $B$ by the comparison of the integral lattices. This uses uniformity and completeness, before perfectoidness of $D$ is known. The preceding argument identifies $D^H=K$. Enlarge $D$ equivariantly to its Swan object. Its $H$-invariants are $K$ and its $G$-invariants are the original base. Apply the subgroup theorem over $K$, transfer the uniform topology back to the original base and split each orbit polynomial of $B$ in this perfectoid target. The splitting argument proves the required assertion for $B$.

This gives the extension step for any finite group and normal subgroup. Strong induction on the order now proves the theorem for finite solvable groups since their nontrivial simple factors have prime order. For a general invariant algebra, pass first to its reduced uniform completion and then to the equivariant Swan enlargement. The solvable-group theorem for the latter supplies the perfectoid target.

### Radical equations in every characteristic

For an arbitrary complete Hausdorff perfectoid Tate base A at p, the
specified uniform completion of the Swan seminormalization of an
A-algebra D is perfectoid if D admits a set of generators each satisfying
either a monic equation of degree at most four, or b^m=a with m>0 and
a in A. This is ScottishTwenty.SwanObject.family_any. The cardinality of
the set, the additional relations, and the exponents are unrestricted.
The theorem perfectoid_family_any uses any subintegral presentation
into a Swan algebra. The more general Image.solvable_generators_any
allows arbitrary separate solvable splitting covers for the generators
and a scalar-fibre condition on the inclusion of the generated subring.

The new point for radical equations is geometric transitivity even when
a residue characteristic divides m. Let K be a geometric residue field.
Write n=m in characteristic zero, and m=ℓ^k n with ℓ the characteristic
and ℓ not dividing n otherwise. In K the roots of the m-th cyclotomic
polynomial are exactly the primitive n-th roots. Equality of two m-th
powers implies equality of their n-th powers by injectivity of
Frobenius. The affine group of ℤ/n therefore moves any pair of labels
to any other pair, where the labels are a cyclotomic root and a radical
root. The map from the affine group of ℤ/m onto the affine group of ℤ/n
is surjective since units lift along these residue class maps. Thus the
same finite solvable group works simultaneously on every fibre.

Embed the reduced radical algebra in the product of algebraic closures
of its residue fields to choose a cyclotomic label independently in each
factor. Its unit powers still satisfy the m-th cyclotomic polynomial.
In the ring of functions on the affine group, take the A-algebra
generated by the two translated labels. It is faithful, integral and
reduced, and its invariants equal A by geometric transitivity and
seminormal descent. The map from the original radical equation into
this algebra has nil kernel. Equivariant Swan enlargement over a base
with perfect residue fields now supplies a solvable splitting equation
for every element of the seminormalization. This uses no trace division.

The universal property of seminormalization transports the splitting
equation of the distinguished root to every algebra satisfying the same
power equation, even when there are further relations. Applying the
solvable cover theorem and the criterion for separate generators gives
the family result. The scalar-fibre specialization for a single power
equation is perfectoid_power_fibres_any.

### The module bound

Let $d$ be the minimum number of module generators of a finite algebra $C$. Apply Cayley–Hamilton for the action of multiplication by $x$ on the finite module $C$. It supplies a monic equation of degree $d$ for every $x\in C$ by faithfulness of the regular representation. When $d\le4$ the symmetric group of that degree is solvable. Apply the separate-generator theorem to the whole algebra as generating set. This argument makes no projectivity assumption and never divides by $d!$.

## 32. Composition, fixed subgroups and specialization

### Iterated radicals and quartics

ScottishTwenty.SwanObject.stages_any gives a presentation-level theorem.
Let A be complete Hausdorff perfectoid Tate at p and D an A-algebra
generated by a union of sets Uₙ. A generator x in Uₙ may satisfy either
a monic polynomial of degree at most four over the subalgebra generated
by the Uₖ for k<n, or a positive power equation over that subalgebra.
Then the uniform completion of the Swan seminormalization of D is
perfectoid. The statement includes p-torsion. Neither a uniform bound on
the depth or exponents nor an assumption on the number of generators is
needed. Arbitrary additional relations are allowed. Integrality is a
conclusion. Solvable.Tower records scalar, sum, product, power-root and
quartic-root operations. SwanObject.tower_any uses this more general
elementwise condition. Theorem perfectoid_tower_any uses a subintegral
presentation of the Swan algebra.

The proof uses a wreath product. Suppose A embeds in E with finite
group G and fixed ring A, and E embeds in D with finite group H and
fixed ring E. Suppose A is Swan with perfect residue fields and E is
reduced. To realize all conjugates simultaneously, embed E into the
product L of the algebraic closures of its residue fields. Extend each
scalar twist by t in G to a map xₜ from D to L using integrality.
Write W=H ≀ G for the regular wreath product. For t in G and d in D
define a function on W by
`cₜ(d)(u,g) = x_{gt}(u(gt) • d)`.
The A-algebra R generated by these functions is integral, reduced and
faithful on A. Right translation preserves R and sends cₜ(d) to
c_{gt}(u(gt) • d). The copy indexed by the identity receives D.

Two geometric specializations of R over the same point of A first
agree on the common E after a G-translation. The residual discrepancies
on the individual twisted copies can be corrected independently by
elements of H. This proves transitivity on geometric fibres, hence
R^W=A by Swan descent. If G and H are solvable, so is W. The solvable
target theorem upgrades R to an actual perfectoid invariant cover.
This is the content of Solvable.wreath and TowerCover.compose. The map
from D need not be injective. The proof does not give the original D
a prescribed action of G.

For a reduced A-algebra B, an element x admits a solvable splitting
equation exactly when it has a finite list of labels on a perfectoid
solvable cover. At every field-valued point of B and every specialization
of the cover above the same base point, the value of x must equal one
of the labels. The forward implication specializes a split equation.
For the reverse, multiply the orbit polynomials of all labels and test
vanishing in algebraic closures of residue fields. Finite collections of
labels admit a common perfectoid cover using the seminormalized tensor
product. Thus arithmetic combinations also have labels.

To adjoin a new element, take the common cover of all coefficients.
Their finitely many possible labels give finitely many equations on
this cover. The universal equations have labels for all roots, because
the map from a root algebra to an arbitrary field extends across its
seminormalization. Place all the upper labels on one cover, compose by
the wreath construction, and use the union of the lists. This proves
Split.power and Split.quartic. Applying the resulting induction to
generators of a subintegral presentation and using the separate-cover
criterion gives the asserted perfectoid completion.

### Nonnormal subgroups and centered orbit tests

Let A be a complete Hausdorff perfectoid Tate ring. Suppose G is a finite
group acting on a Swan-seminormal integral extension B with fixed ring A.
Fix a pseudouniformizer for the uniform completion.

For every subgroup H of G, perfectoidness of the uniform completion of B
implies that of the completion of B^H. Indeed a perfectoid splitting
target for B supplies simultaneous splittings of the orbit polynomials
of B^H. The scaled descent theorem and Swan seminormality of B^H apply.
Conversely, if H is solvable, perfectoidness for B^H implies the same
for B by the closed-embedding comparison on completions and the solvable
subgroup theorem. This argument does not require H to be normal, so a
single Sylow p-subgroup suffices.

Write p^k for the p-part of |G|, and fix compatible pseudouniformizers
v_i in A with v_0^p dividing p in A°. Write T for the integral closure
of A° in B. Perfectoid completion is equivalent to the following test.
For each x in T whose G-orbit has size prime to p and whose sum of
distinct conjugates is zero, there is a y in T with x congruent to
y^(p^(k+1)) modulo v_0^p T.

Necessity follows by iterating Frobenius lifting. For sufficiency first
drop the trace condition by subtracting the orbit average, which belongs
to A° since the orbit size is a unit. The removed scalar admits deep
roots modulo p and the translation preserves orbit size. Next take
x invariant by a Sylow subgroup P. Its orbit size divides the index of P.
Multiply the lifting congruences over P to obtain

    (x − Norm_P(y)^p)^(p^k) ≡ 0 mod v_0^p T.

Integral closedness inside B gives divisibility of the base of this
power by v_k^p. Since the norm and the error are fixed and v_k is a
unit in A, this divisibility holds in the fixed lattice too.
This proves Frobenius lifting at positive precision on B^P. The
nonnormal subgroup theorem concludes.

The centered test remains open for general nonsolvable actions.

Formal interfaces are in the namespace ScottishTwenty.Solvable.

* FixedAny contains perfectoid_fixed_any, perfectoid_iff_fixed_of_solved
  and perfectoid_iff_fixed, the arbitrary subgroup, conditional converse
  and solvable converse results.
* SylowAny constructs the solvability proof for finite p-groups and
  proves perfectoid_iff_sylow and solvedAny_iff_sylow, the versions
  for individual algebras and universally quantified actions.
* NormDepth proves fixed_norm_root, including descent of divisibility
  and integral elements from an invariant product.
* PrimeOrbit proves perfectoid_iff_sylow_roots for one Sylow subgroup,
  followed by the intrinsic perfectoid_iff_prime_orbits criterion.
* TraceOrbit defines orbitTrace as a sum over the orbit itself and
  proves perfectoid_iff_trace_zero.

### Simple groups over the same base

For fixed base, parameter and prime, the full finite-algebra question is equivalent to the finite group assertion just for the alternating groups on two copies of $n$ letters, $n\ge 5$. Double any permutation by letting it act on the two copies in the same way. This is an embedding into the alternating group since the two signs multiply to one. The test for a single operator pulls back along any finite group embedding by coinduction. Apply this to the prime-power permutations in each symmetric group. The smaller symmetric groups are already covered by solvable descent. These alternating groups are simple, so this also proves the equivalence with testing all simple groups at this same base.

One may first pass to the regular action and then double. For each $n\ge 5$ and prime power $k\le n$ one operator then suffices. On each copy it consists of $n!/k$ cycles of length $k$. The proof in [Doubled](../../LocalPerfectoid/Questions/Q20/Doubled.lean) passes through conjugacy in the symmetric group on one copy and therefore does not assume that conjugacy classes stay intact in an alternating group.

### Specializing the coefficient ring

In [Specialized](../../LocalPerfectoid/Questions/Q20/Specialized.lean) each generator can come by specialization from a different integral extension with perfectoid uniform completion. The continuous map on Tate bases carries power-bounded elements to power-bounded elements. Mapping a monic equation shows that integral lattices map to integral lattices. Powers of the source parameter map into arbitrarily small powers of the target parameter times the power-bounded subring, which proves continuity before completion. The extended maps land in the closed subring generated by base scalars and bounded compatible roots. The subintegral argument for separate generators applies. For a monic polynomial it is enough to know the uniform completion theorem on the original root algebra after Swan seminormalization. Its map to the Swan target extends uniquely across that seminormalization.

## 33. Deforming to a finite étale equation off a principal closed set

[Reduction to generically étale prime-degree equations](../../LocalPerfectoid/Questions/Q20/EtaleTest.lean) fixes the residue prime $p$ and an arbitrary bound $m$. Over **all** complete Hausdorff perfectoid Tate bases, Problem 20 for the uniform completion is equivalent to the following restricted assertion. Test the Swan seminormalization of $R[X]/(F)$ only for monic $F$ of prime degree above $\max(m,p)$ such that the root algebra becomes finite étale after inverting one nonzerodivisor in $R$. The test concerns the uniform completion over $R$ itself, including the ramification locus. The proof changes the base by a split perfectoid extension and specializes back. This equivalence leaves the restricted assertion to prove.

### Critical values

Assume the base $A$ is nonzero. Start with any monic equation $F(x)=0$ and multiply $F$ by a power of $X$ to obtain a monic $P$ of prime degree $n$ greater than the prescribed bound, $\deg F$ and $p$. Then $n$ is a unit in $A$. Consequently $P'/n$ is monic, and in the finite $A$-algebra obtained by adjoining a root $c$ of $P'/n$, the element $P(c)$ satisfies some monic equation $H$. Equivalently $P'$ divides $H(P)$. This argument uses no separability of the critical points. Hence in any $A$-algebra $R$, for $t\in R$,

$$
H(t) \in (P(X)-t,P'(X)) \subseteq R[X].
$$

Indeed the difference $H(P(X))-H(t)$ is divisible by $P(X)-t$. This is the calculation in [Critical](../../LocalPerfectoid/Questions/Q20/Critical.lean).

### A split perfectoid deformation

For a monic polynomial \(H\in A[X]\) of degree \(d\) over any complete
Hausdorff perfectoid Tate ring, `ScottishTwenty.Image.deform` constructs a
complete Hausdorff perfectoid Tate algebra \(R\) with a continuous retraction
to \(A\) and a parameter in the kernel at which \(H\) is regular.
No nonzerodivisor assumption on \(p\) or on the constant coefficient is used.

Use the Gauss completion of \(A[\mathbf Q_{\ge0}]\), with \(Y\) the
monomial of exponent one. The constant term map is the retraction.
Multiplication by \(Y^d\) reflects membership in the coefficientwise
power-bounded lattice \(U\), by reading each coefficient at the shifted
index. For a pseudo-uniformizer \(w\) from the base and \(z=w^n\) sufficiently
small, the expression
\[
 z^d H(z^{-1}Y)=Y^d+w b
\]
has \(b\in U\), by continuity of the homogenized polynomial at zero.
To check that \(c=Y^d+w b\) acts injectively even after completion, suppose
\(c x\in U\). For large \(m\) one has \(w^m x\in U\). Descend in \(m\)
using \(Y^d w^m x=w^m c x-b w^{m+1}x\) to conclude that \(x\in U\).
Scaling gives the same implication for every \(w^n U\). Thus any net sent
to zero by multiplication by \(c\) already tends to zero. This implies
injectivity on the separated completion. Taking \(t=z^{-1}Y\) proves the
assertion.

### Specialization and the quantifiers

Use the preceding extension $A\to R$ and its retraction $e$. The polynomial $Q=P-t$ is monic of degree $n$, and $d=H(t)$ is regular. After any scalar map on which $d$ becomes a unit, the displayed identity gives a Bézout relation for $Q,Q'$. The resulting monogenic algebra is finite and standard étale. The formal proof uses the standard étale pair with auxiliary polynomial one, and identifies its ring with the root algebra by inverse maps.

Now apply the restricted assertion over **$R$**, before localizing. As $e(t)=0$, the original element $x$ satisfies the specialization of $Q$, even though $d$ need not specialize to a regular element. For a Swan target the resulting map of root algebras extends across the Swan seminormalization. Thus [Specialized.root](../../LocalPerfectoid/Questions/Q20/Specialized.lean) applies. Every element in an arbitrary integral Swan extension is obtained this way. The theorem on generation by specialized images gives perfectoid uniform completion. Over the zero ring the assertion is immediate. Conversely every root algebra of a monic polynomial is finite.

This reduction allows arbitrarily singular specializations. It would be incorrect to apply a theorem only about the perfectoidness of the localized extension, since the specialization can lie entirely over the omitted closed subset.

## 34. Separated tame critical points

Write \(S=A^\circ\) for a complete Hausdorff perfectoid Tate ring \(A\) at \(p\). Let \(F\in S[X]\) be monic. Suppose there is a finite family \(a_i,t_i\in S\), \(m_i\ge1\), \(U_i\in S[X]\), satisfying
\[
 F(X)=(X-a_i)^{m_i}U_i(X)-t_i^{m_i},\qquad
 F'(X)=c\prod_i (X-a_i)^{m_i-1}.
\]
Assume \(c,m_i,U_i(a_i)\) and \(a_i-a_j\) for \(i\ne j\) are units in \(S\).
Then the uniform completion of the Swan seminormalization of \(A[X]/F\) is perfectoid. The same holds for every integral Swan seminormal \(A\)-algebra \(B\) subintegral over \(A[X]/F\). This is exactly `ScottishTwenty.Critical.Data.statement` and `.perfectoid`. The critical values may vanish on arbitrary closed loci, even everywhere. There is no solvability hypothesis on a splitting group.

### A finite étale auxiliary algebra

Over \(S\) impose the equations
\[
 F(x)=0,\qquad (x-a_i)y_i=t_i,\qquad y_i^{m_i}=U_i(x)
\]
to obtain \(E\). All generators are integral. To prove étaleness, lift an arbitrary solution across a square-zero ideal. Starting with any lifts, put \(b_i=x-a_i\), \(c_i=m_i y_i^{m_i-1}\), \(e_i=b_i y_i-t_i\), \(h_i=y_i^{m_i}-U_i(x)\), and \(\delta_i=m_iU_i(x)+b_i U_i'(x)\). The correction \(u\) to \(x\) must satisfy
\[
 F'(x)u=-F(x),\qquad \delta_i u=b_i h_i-c_i e_i .
\]

These equations are compatible. Multiplying the \(i\)-th equation by \(b_i^{m_i-1}\) recovers the first by the square-zero condition, and the \(b_i\) are pairwise comaximal. Thus any two of the last equations have compatible right sides. The coefficients generate the unit ideal by the derivative factorization and the unit values at \(a_i\). A Bézout combination gives a unique \(u\). For each \(i\), the equations for the correction to \(y_i\) have comaximal coefficients \(b_i,c_i\), with compatibility exactly the displayed equation for \(\delta_i u\). This proves unique lifting. The algebra is finitely presented, giving `Data.etale` and `Data.finite`.

### Repairing a root simultaneously

In \(A\otimes_S E\), two geometric points over the same \(A\)-point agreeing on \(x\) can differ only when \(x=a_i\). At such a point \(t_i=0\), all other \(y_j\) are uniquely determined, and \(y_i\) ranges over the roots of the monic separable polynomial \(H_i(Y)=Y^{m_i}-U_i(a_i)\). Every such root occurs. Call an element constant on each such geometric fibre compatible. The image of \(B\) is precisely the compatible elements of \(A\otimes_S E\). Indeed, subintegrality gives a unique map from \(B\) to this Swan seminormal algebra, and lifting geometric points proves injectivity. For the reverse inclusion use geometric descent since \(B\) is Swan, the larger ring is reduced and integral over \(B\), and all residue fields of \(B\) are perfect. Smooth base change of relative integral closure shows every integral element of the larger ring comes from \(E\).

Choose a pseudo-uniformizer \(v\in S\) with \(v^{p^2}\mid p\) as in `Critical.adjustment`. The principal approximation theorem and the close-roots estimate give the following consequence for any radical ideal \(I\) of \(A\).
\[
 c\in S,\quad c^p\in (I\cap S)+v^{p^2} S
 \implies c\in (I\cap S)+v^p S.
\]
For compatible \(z\in E\), étale Frobenius lifting gives \(z=u^p-v^{p^2}r\) in \(E\). At branch \(i\) write \(u,r\) as polynomials \(P,Q\) in \(y_i\) over \(S\), with \(\deg P<m_i\). This uses the unit differences of the critical points. Let \(I=\sqrt{t_i A}\). The remainder of \(P^p-v^{p^2}Q\) modulo \(H_i\) is constant modulo \(I\cap S\) by constancy on all geometric fibres over \(A/I\).

Pass now to \(S/((I\cap S)+v^{p^2} S)\), which may have nilpotents. Here \(H_i\mid P^p-d\) for a scalar \(d\). The derivative of the dividend vanishes. Repeated differentiation, cancellation of monic factors and coprimality of \(H_i\) with its derivative give \(H_i^p\mid P^p-d\). By degree, \(P^p=d\). Thus each nonconstant coefficient of \(P\) has \(p\)-th power zero in this quotient. The preceding estimate produces \(R_i\in S[Y]\) with \(P-v^pR_i\) constant modulo \(I\cap S\).

The single correction \(y=u-v^p\sum_i R_i(y_i)\) works on every branch, since all terms with other indices already agree there. Then \(z-y^p=v^p w\) in \(E\), and \(w\) is compatible because \(v\) is a unit in \(A\). Descending \(y,w\) gives integral Frobenius lifts modulo \(v^p\) in \(B\). This proves the completion claim.

This theorem still requires the displayed critical factorization over the full integral lattice and the chosen roots of the negative critical values. Neither follows from generic étaleness alone. Wild critical multiplicity or collision of distinct critical sections in the special fibre needs further work.

## 35. Finite group descent for the monogenic assertion

### Passing to finite invariants before completion

For an integral algebra D over a complete perfectoid Tate base A,
suppose the uniform completion of D is perfectoid. A finite group G
acting on D over A need not have fixed ring equal to A. Then
`ScottishTwenty.Solvable.fixed_completion` shows that the uniform
completion of the algebraic fixed ring is perfectoid as well.

Write T for the integral closure of A° in D. For fixed x in T write
\(k=v_p(|G|)\) and \(N=p^{k+1}\). Choose \(t\) from the compatible
pseudo-uniformizer roots with \(t^N\mid p\). Choose
\(y^N\equiv x\pmod{t^N}\) by the precompletion Frobenius criterion.
All conjugates of y agree modulo t, by raising their differences to
the Nth power and using integral closedness. By the invariant
approximation from Problem 3, the elementary symmetric polynomial of
degree \(p^k\) in the conjugates, normalized by a scalar inverse of
\(\binom{|G|}{p^k}\) modulo p, is an invariant z congruent to
\(y^{p^k}\) modulo t. Thus \(z^p\equiv x\pmod t\). The congruence
itself descends to the fixed lattice because t becomes invertible
in D. No hypothesis on p-torsion, reducedness, or the group order
is required.

### Scalar extension and the invariants of the seminormalized equation

Let \(A\) be complete Hausdorff perfectoid Tate, and \(A\to R\)
injective, equipped with a finite group of \(A\)-automorphisms of \(R\)
with fixed ring \(A\). No topology on \(R\) is required. For monic
\(F\in A[X]\), the comparison
\[
  (A[X]/F)^{\rm sn}\longrightarrow(R[X]/F)^{\rm sn}
\]
is injective and identifies its source with the fixed ring. This is
`ScottishTwenty.SwanObject.root_invariants`.

Before seminormalizing, divisibility by the monic polynomial is detected
after the scalar extension, by the remainder theorem. The resulting
injection is fixed by the coefficient action, which leaves the formal
root fixed. Two field-valued points of the larger ring that agree on the
smaller agree on the root. Their restrictions to \(R\) are conjugate by
the orbit polynomial argument, so the points themselves are conjugate.

The general comparison `invariant_change` passes this description through
both seminormalizations. Lift the map and the action by universality.
Injectivity follows from the nil kernel of the upper seminormalization
map and the subintegral lifting criterion for the lower one. Conjugacy
on field points persists by uniqueness of extensions. An invariant in
the upper seminormalization is therefore constant on every geometric
fibre over the lower one. The latter is integral over \(A\) and hence
has perfect residue fields. Swan geometric descent puts that invariant
in the image. Uniqueness of the lift proves the reverse inclusion.

### Changing the base before completion

Suppose in addition that $R$ is a complete Hausdorff perfectoid Tate ring, that the structural map embeds $A$ topologically, and that every group element acts continuously. Power-bounded elements of $R$ are integral over $A^\circ$ by their orbit polynomials. Thus the integral closures of $R^\circ$ and $A^\circ$ in the upper Swan object agree. The precompletion Frobenius criterion transfers between coefficient rings even with unrelated parameters. Passing to the fixed algebra and using the comparison just proved gives [base_descent](../../LocalPerfectoid/Questions/Q20/BaseDescent.lean).

The same argument with the generator theorem gives two permanence results. A surjection between integral algebras preserves perfectoid uniform completion, since every generator of the target lifts. A subintegral enlargement preserves it as well, since the images of the original algebra already give scalar values in the fibres. In particular one may first prove perfectoidness of the completion of an equation and then pass to its Swan seminormalization. The converse is not used.

## 36. Removing the chosen roots of the critical values

The conclusion above holds for a monic polynomial \(F\in S[X]\) whenever
\[
  F'=c\prod_i (X-a_i)^{n_i},\quad
  (X-a_i)^{n_i+1}\mid F-F(a_i)
\]
over \(S=A^\circ\), with \(c\) and the differences of distinct labels units. Differentiating the divisibility identity, cancelling the monic factor \((X-a_i)^{n_i}\), and evaluating at \(a_i\) gives
\[
  (n_i+1) U_i(a_i)=c\prod_{j\ne i}(a_i-a_j)^{n_j}.
\]
This yields both required unit conditions. For the remaining roots, apply the affine group construction to each radical equation, collect the resulting solvable perfectoid covers and pass to a complete faithful invariant cover with continuous action. The roots all lie in its power-bounded subring since their positive powers do. The previous theorem applies over that ring. Finite-group descent of the Swan monogenic assertion then proves `Critical.separated`.

The divisibilities follow from the derivative identity if all positive integers up to each \(n_i\) act by non-zero-divisors on \(S\). Indeed, if \(F-F(a)=(X-a)^k U\) with \(1\le k\le n\), differentiating and cancelling \((X-a)^{k-1}\) gives \(kU(a)=0\). Thus the vanishing order increases by one. This is `Critical.separated_of_regular`. In particular, simple critical points require only the displayed factorization of the derivative with pairwise unit differences, as in `Critical.simple`.

## 37. Nonsplit critical points

### A single equation yields a simultaneous splitting

For a monic polynomial \(P\) of degree \(n\), suppose the Swan object
of \(A[X]/P\) has perfectoid uniform completion. Then \(P\) splits over
a complete Hausdorff perfectoid Tate extension \(R\) with a continuous
action of \(S_n\), with \(A\hookrightarrow R\) a topological embedding
onto the fixed ring. The result is
`ScottishTwenty.SwanObject.Statement.splitting`. The action may be wild
and the roots may have multiplicities.

Take the subalgebra generated by the labelled roots in the ordered
splitting algebra. The action preserves this subalgebra, which still
contains the base faithfully. Its maps to a field above any base map
are conjugate since their lists of roots differ by a permutation. Now
pass to its Swan object. The action lifts and its fixed ring is still
\(A\) by geometric descent. Each labelled root is the image of the
class of \(X\) in \(A[X]/P\). The subintegral extension property gives
a map from the Swan object of that single-root algebra. Consequently all
the generators are images from a source whose completion is perfectoid,
and `Image.generated` applies. This argument for arbitrary families of
roots is `Statement.from_roots`. Finally `Solvable.cover_any` passes the
splitting and fixed-ring description to the completed ring.

### Applying the splitting theorem to the derivative

Let $F,H\in A^\circ[X]$ be monic with $F'=cH^n$ for a unit $c$, where $n<p$ and $H,H'$ generate the unit ideal. The [étale integral model](../../LocalPerfectoid/Questions/Q20/SeparableModel.lean) of the equation $H=0$ is obtained by adjoining a root over $A^\circ$. Its base change surjects onto the desired root algebra over $A$ by the generator description. Passing to that quotient and to its Swan seminormalization preserves perfectoid uniform completion. We may therefore use the simultaneous perfectoid splitting just proved for $H$.

All labelled roots belong to the power-bounded subring by integrality, so the splitting already holds in that subring. Evaluating the Bézout identity at one root makes the product of all its differences with the other roots a unit. In particular each difference is a unit. The positive integers up to $n$ are units too, since they are prime to $p$. Applying the criterion of Section 36 upstairs and scalar descent downstairs proves [Critical.of_power](../../LocalPerfectoid/Questions/Q20/NonsplitCritical.lean). Taking $n=1$ and normalizing the derivative gives [Critical.of_separable_derivative](../../LocalPerfectoid/Questions/Q20/SeparableDerivative.lean).

This proof requires no separability of $F$. It works without assuming a coefficient field, torsion-freeness or solvability. It leaves open the case of critical points coalescing in the special fibre and arbitrary wild ramification.

## 38. An alternative proof via Laurent shells

This is a mathematical argument for review. It uses the finite étale
[almost purity theorem over a perfectoid Tate ring](https://arxiv.org/pdf/1709.07343#page=26) (Theorem 6.1(i)), namely that a finite
étale algebra in its finite-module topology is again perfectoid. This
input remains outside the Lean results used here. The route avoids
perfectoidization of arbitrary finite algebras and descent in the
v-topology. Crucially it uses a quotient of a product of perfectoids
only to encode a boundary value. The function ring on the punctured
space itself need not be perfectoid in this argument.

### Induction and the open stratum

Take a finite algebra B with an action of a finite group G and invariant
ring the complete perfectoid Tate ring A. It suffices to consider reduced
B, since we can start with the subalgebra generated by the ordered
roots in the reduced ambient ring of Section 16. We will prove that
the uniform completion of the Swan seminormalization of B is perfectoid.
At each step it suffices to find a complete perfectoid Tate G-algebra P
containing A as a closed embedded invariant ring and receiving B by an
equivariant map. Indeed, extend the map to the Swan seminormalization
by its universal property. Its invariant ring is A, by geometric
descent over A or the subintegral mapping property. Every orbit
polynomial therefore splits in P, and the finite-invariant splitting
theorem applies.

For any reduced quotient A' of A which is a complete perfectoid Tate
ring in its quotient topology, put
\(B'=(B\otimes_A A')_{\rm red}\). Then \((B')^G=A'\).
Injectivity follows by lying over. Two maps of B' to an algebraically
closed field agreeing on A' restrict to two maps of B differing by G
and hence themselves differ by G. Thus an invariant of B' descends by
geometric descent. The same proof, or the orbit polynomial argument
in Section 31, shows that the uniform completion of the Swan
seminormalization of B' has fixed ring A'. The embedding of A' is
closed and topological by reflection of integrality.

Induct on the largest number r of distinct points of any geometric
fibre in characteristic zero. If there are none, every residue characteristic is p because integers prime to p are units, so reducedness gives
p=0 and the positive-characteristic theorem applies. For r positive,
choose a finite list of elements y in B such that some y separates
each geometric fibre of r points in characteristic zero. For example,
given algebra generators \(b_0,\ldots,b_{l-1}\) use
\(\sum t^i b_i\) for more than \(\binom r2(l-1)\) distinct integers
t. A secondary induction is on the length of such a list. If the list
is empty, the bound drops to r−1.

For the first y write \(s_j=\sum_{g\in G} g(y)^j\) and take
\[
 d=p |G|\det (s_{i+j})_{0\le i,j<r}.
\]
Scale d by a power of a pseudo-uniformizer so that d lies in A°.
The nonzero locus of d consists exactly of the characteristic-zero
fibres of r points separated by y. Indeed, all points in a geometric
fibre form one orbit. The matrix is the product of the Vandermonde
matrix, a diagonal matrix of multiplicities and the transpose.
Consequently B[1/d] is finite étale over A[1/d]. To see this without
a flatness assumption, for each b in B solve the linear system with
the above matrix and right-hand side
\((\sum_g g(b)g(y)^i)_i\). The resulting polynomial in y of degree
less than r equals b on all geometric points where d is invertible
by the Vandermonde calculation, hence in B[1/d] by reducedness.
The same matrix gives independence of \(1,y,\ldots,y^{r-1}\).
The monic equation of degree r obtained by expressing \(y^r\)
in this basis has r distinct roots on every geometric fibre there.
This proves the assertion.

Set \(A_0=A/\overline{\sqrt{dA}}\), a complete perfectoid Tate
ring by the closed-radical theorem. At every geometric fibre of
cardinality r in characteristic zero over this base the first y
fails to separate. Base change preserves geometric fibres after
reduction. Apply the induction with the remaining list to
\(B_0=(B\otimes_A A_0)_{\rm red}\). This gives a perfectoid
completion \(P_0\) of its Swan seminormalization with
\(P_0^G=A_0\). This step includes arbitrary p-torsion.

### Quantitative gluing near d=0

Choose a pseudo-uniformizer \(\pi\) with compatible p-power roots
and \(\pi^{8p}\mid p\) in A°. Normalize all rank-one spectral norms
by \(|\pi|=c\) for some fixed \(0<c<1\). Write
\(n_i=M^i\) with M a power of p at least 6. Use the following
affinoid subdomains of the base.
\[
 U_i=\{|d|\ge c^{n_i}\},\qquad
 W_0=U_0,\quad W_{i+1}=\{c^{n_{i+1}}\le |d|\le c^{n_i}\},
 \qquad V_i=\{|d|=c^{n_i}\}.
\]
The rational inequalities themselves are taken at all ranks, with
\(\pi^{n_i}\) in place of \(c^{n_i}\). Denote the finite étale
algebras obtained by base change of B to the sections on these
domains by \(D_i,E_i,F_i\), respectively. These are perfectoid
by finite étale almost purity. Their maps are rational restrictions
by the ordinary base-change property for finite étale algebras.
Their fixed rings are the base sections by averaging after inverting
d. The spectral norms on these base sections agree with the restricted
ones since the finite étale algebras are faithfully flat, including
the harmless case of empty domains.

Write \(c_0(E_i)\) for sequences of sections with norms tending to
zero. The adjacent difference map
\[
 \delta:c_0(E_i)\longrightarrow c_0(F_i),\qquad
 \delta(x)_i=x_i|_{V_i}-x_{i+1}|_{V_i}
\]
is onto. More precisely, if every component of the input has norm
at most \(c^a\), a solution has norms at most \(c^{a-4}\), for
each integer a.

For the proof, fix i. Use relative approximation with threshold
\(c^{n_{i+1}}\) to choose a power-bounded \(d'\) with compatible
roots satisfying
\[
 |d-d'|\le c\max(|d|,c^{n_{i+1}}).
\]
The associated rational cuts for the two thresholds are unchanged.
Write \(\lambda=(d')^{1/n_i}\) using the chosen roots.
On \(V_i\) this is a unit of norm c with inverse of norm
\(c^{-1}\), globally it has norm at most one, and on \(V_{i+1}\)
its norm is at most \(c^M\). Given a discrepancy of norm at most
\(c^b\) on \(V_i\), divide it by \(\lambda\) and split it on
\(D_i,E_{i+1}\) using the Laurent cover of \(D_{i+1}\). The
integral Laurent estimate of Section 5, applied to
\(\pi^{n_i},d'\), costs at most \(c^{-3}\). For a real norm bound rather than an integral power of \(c\), round the input bound up to a power of \(c\), losing at most \(c^{-1}\). Apply the estimate of Section 5 with \(w=\pi^{1/p}\) to lose at most another \(c^{-3/p}\), so the bound \(c^{-3}\) still holds. The zero input uses the zero splitting. Multiply both
resulting sections by \(\lambda\). We obtain a solution of norm
at most \(c^{b-4}\) whose right component on \(V_{i+1}\)
has norm at most \(c^{b+M-4}\).

Extend the left component to all earlier shells by restriction from
\(D_i\), keep the right component on shell \(i+1\), and put zero
on the rest. This corrects the discrepancy on \(V_i\), leaves all
earlier differences unchanged, and introduces a discrepancy only on
\(V_{i+1}\), smaller by the factor \(c^{M-4}\). Correct successively
for increasing i. The discrepancy at step i is bounded by the maximum
over \(j\le i\) of
\(c^{(i-j)(M-4)}\|z_j\|\), where z is the given input. This tends
to zero, so the series of corrections converges in the complete
nonarchimedean space \(c_0(E_i)\), proving the assertion.

### The boundary condition and the splitting cover

The ring \(E=\prod^b E_i\) of bounded sequences and the quotient
\(E_*=E/c_0(E_i)\) are perfectoid. Their spectral norms are the
supremum and limsup respectively. For the quotient, a class of norm at
most one can have representatives with norms slightly larger than one.
For precision \(\pi^p\), take a sufficiently late tail on which all
norms are at most \(c^{-1}\). Multiply by \(\pi^p\), take roots
coordinatewise modulo \(\pi^{2p}\), then divide the roots by
\(\pi\). The resulting class has norm at most one by the limsup
bound and solves the equation to precision \(\pi^p\). The same
applies to the analogous overlap quotient \(F_*\).
Here and below a pseudo-uniformizer whose p-th power divides p
gives the standard Frobenius criterion for a complete uniform Tate ring.

Every element of B gives a bounded sequence in E by integrality.
Its image in \(E_*\) factors through \(B_0\), because d tends to
zero, the scalar map is continuous, and \(E_*\) is reduced. Since
\(E_*\) is Swan, this map extends uniquely across the Swan
seminormalization and then to a continuous equivariant map
\(\theta:P_0\to E_*\). Indeed the integral lattice maps into the
power-bounded subring by integral closedness. The two composites to
\(F_*\) coincide, since they agree on \(B_0\), and uniqueness
applies again.

Define the closed G-stable subalgebra
\[
 P=\{(x,z)\in E\times P_0:\delta x=0,\quad [x]=\theta z\}.
\]
Here the difference formula is also used on bounded sequences.
There is an equivariant ring map \(B\to P\). The maximum norm
is power-multiplicative on P, so its unit ball is the power-bounded
subring. Take \((x,z)\) in that ball. First choose \(w\in P_0^\circ\)
with \(w^p\equiv z\bmod \pi^{7p}\). Choose a bounded sequence y
representing \(\theta w\). Then
\(\limsup\|y_i^p-x_i\|\le c^{7p}\), so after replacing finitely
many terms by local solutions we have
\(\|y_i^p-x_i\|\le c^{6p}\) for every i. In particular each
\(y_i\) has norm at most one. The differences \(\delta y\)
tend to zero by the equality of the two composites to \(F_*\).
Their norms are at most \(c^6\), by taking p-th powers and using
\(\pi^{8p}\mid p\). Solve \(\delta u=\delta y\) with
\(u\in c_0(E_i)\) and \(\|u\|\le c^2\) by the quantitative
gluing just proved. Then \((y-u,w)\in P^\circ\) and its p-th
power agrees with \((x,z)\) modulo \(\pi^p\). Thus P is perfectoid.

Finally \(A\to P\) is isometric. A rank-one point of the base lies
in some shell or kills d, and the latter points are those of
\(A_0\). For a fixed pair \((x,z)\), the boundary value z is in
\(A_0\), so subtract a lift in A. The remaining sections are
compatible **base** sections with norms tending to zero. Glue the
first i+1 of them to a section on \(U_i\) by finite Laurent gluing.
Its difference with zero on \(\{|d|\le c^{n_i}\}\) has norm
at most \(\|x_i\|\) on the overlap. Using the unweighted integral
Laurent estimate over A as above, adjust both sections by quantities
tending to zero and glue to \(a_i\in A\). The images of the
\(a_i\) converge in P to \((x,0)\), because every later shell
and the boundary lie on the inner side. The image of A is closed.
This proves \(P^G=A\) and finishes the induction.

### What has been checked

[DecayCorrection](../../LocalPerfectoid/Questions/Q20/DecayCorrection.lean) proves convergence and exact correction for the adjacent difference map. [ShellSplitting](../../LocalPerfectoid/Questions/Q20/ShellSplitting.lean) derives the estimate from a one-cut splitting and the weight bounds. [ShellRoots](../../LocalPerfectoid/Questions/Q20/ShellRoots.lean) produces the compatible approximate roots, including their prescribed image modulo null sequences. Here one can take the splitting constant $c^{-3}$, inverse weight bound $c^{-1}$, leakage bound $c^M$, initial root precision $s=c^6$ and final precision $r=c$. Section 40 proves the global construction from local estimates in Lean. The identification of the local rings and the application of almost purity are still mathematical arguments in this section.

## 39. Trace minors and the remaining comparison

[The trace-minor theorem](../../LocalPerfectoid/Questions/Q20/GramTest.lean) gives an equivalent form of the general uniform completion question at each $p$, with the perfectoid base $A$ allowed to vary. Take a finite reduced algebra $B$ with an action of a finite group $G$ and $A=B^G$. Take $d\in pA$ such that $B[1/d]$ is étale over $A[1/d]$. Put $I=\overline{\sqrt{dA}}$. The remaining assertion is that perfectoid uniform completion after Swan seminormalization for $B/\sqrt{IB}$ over $A/I$ implies the same for $B$ over $A$. Lean proves the equivalence, including preservation of invariants on the closed quotient and the finite étale locus produced by the trace minors. The analytic gluing implication itself remains to be proved in Lean.

### Choosing the finite étale locus by orbit trace minors

Fix a finite group G acting on a reduced finite algebra B with
\(A=B^G\) a complete perfectoid Tate ring. Write
\(t(x)=\sum_{g\in G}g(x)\), regarded as an A-linear map to A.
Choose a finite family \((b_i)_{i\in I}\) generating B as an A-module.
For two ordered r-tuples u and v from I, use the cut
\[
 d_{u,v}=p|G|\det\big(t(b_{u(i)}b_{v(j)})\big)_{1\le i,j\le r}.
\]
Tuples may repeat indices. These expressions commute with equivariant
quotients carrying A to the new fixed ring. All cuts of size greater
than the size of I vanish by repetition of rows.

Assume all cuts of size r+1 vanish and set \(d=d_{u,v}\) for one cut
of size r. Then \(B[1/d]\) is finite étale over \(A[1/d]\).
This also works for r=0, with empty determinant one. Here is a proof
that supplies the needed freeness without imposing any flatness
assumption.

* On this localization the group order is a unit and B remains reduced.
  The radical of the orbit trace pairing is zero. Indeed, if
  \(t(yx)=0\) for all y, apply a field point f of B and collect
  the distinct characters \(\varphi=f\circ g\) with multiplicities
  \(m_\varphi\). All translates s(x) satisfy the same equations.
  Independence of distinct multiplicative characters gives
  \(m_\varphi\varphi(s(x))=0\) for each character and each s.
  Taking \(s=g^{-1}\) and summing over the distinct characters gives
  \(|G|f(x)=0\). Thus x vanishes modulo every prime and is zero.
* Put \(M=(t(b_{u(i)}b_{v(j)}))_{i,j}\). Its determinant is a unit.
  For any generator \(b_k\), let
  \(w=M^{-1}(t(b_{u(i)}b_k))_i\). Border M by the column for k
  and the row for an arbitrary generator \(b_l\).
  Its determinant is zero by the next-size hypothesis. The Schur
  complement therefore gives
  \(t(b_l(b_k-\sum_j w_j b_{v(j)}))=0\).
  The radical calculation and generation imply
  \(b_k=\sum_j w_j b_{v(j)}\). These columns are independent by
  invertibility of M, hence form a basis. Transposing gives the same
  assertion for the rows.
* In any geometric fibre the orbit sum is still scalar valued by
  base change, and M remains invertible. A nilpotent x in the fibre
  pairs to zero against every y, since the orbit sum of xy is
  nilpotent and comes from the ground field. The bases just found
  force x=0. The fibres are thus reduced over algebraically closed
  fields. The usual discriminant criterion for finite free algebras
  yields étaleness. This avoids identifying t with the algebra trace.

Consequently every A-algebra S on which d becomes a unit has
\(S\otimes_A B\) finite étale over S. The Lean theorem
`ScottishTwenty.Shell.etale_of_minor` proves this étaleness statement,
using `group_radical`, `minor_basis` and `reduced_of_minor`.

Over \(A_0=A/\overline{\sqrt{dA}}\), replace B by the reduction of
its base change. This still has fixed ring \(A_0\), and the images
of the generators still span. The cut d vanishes and all earlier
vanishings persist. Eliminating the finitely many cuts of each size
in turn leads to the empty determinant case \(p|G|=0\). Here p
vanishes, since the factors of the group order coprime to p are
units and A is reduced. The characteristic p theorem applies. Thus
it suffices to prove the analytic gluing step for a single d with
these open and closed properties.

### Precise reduction

[finite_iff_reduced](../../LocalPerfectoid/Questions/Q20/OrbitTest.lean) first reduces the question at a fixed base to genuine finite reduced algebras with a finite group action. In an integral Swan extension with invariant ring $A$, each element lies in the algebra generated by its finite orbit. This is a finite module by integrality and it inherits reducedness and the invariant ring. Extend the inclusion to its Swan object and then apply the theorem on generation by images.

For every trace cut, [reduced_quotient](../../LocalPerfectoid/Questions/Q20/RadicalQuotient.lean) constructs the reduced closed fibre, with kernel exactly $\sqrt{IB}$. The theorem uses the Swan property of the closed base and the perfectness of its residue fields. The [open comparison](../../LocalPerfectoid/Questions/Q20/OpenFixed.lean) applies over any $A$-algebra in which the group order is invertible. In both comparisons the maps respect the action, so the trace identities survive on the images of the same generating family.

[remove_minor](../../LocalPerfectoid/Questions/Q20/KillMinor.lean) applies the proposed gluing implication exactly once. The induction hypothesis is used on the quotient by the closure of the radical of the new cut. [all_ranks](../../LocalPerfectoid/Questions/Q20/GramTest.lean) assembles the two finite inductions, and [finite_iff_step](../../LocalPerfectoid/Questions/Q20/GramTest.lean) gives the equivalence. [Step](../../LocalPerfectoid/Questions/Q20/ShellStep.lean) writes the open condition as étaleness after every scalar extension making $d$ a unit. This follows from étaleness over $A[1/d]$ by base change, and includes that localization as a special case. It uses no presentation of a perfectoid object on an infinite or punctured open.

## 40. The perfectoid target and the boundary quotient

### Which map has to be constructed?

Fix a perfectoid Tate ring $A$ and an integral $A$-algebra $B$ with an action of a finite group $G$ and $A=B^G$. Theorem [statement_iff_target](../../LocalPerfectoid/Questions/Q20/TargetReduction.lean) identifies perfectoidness of the uniform completion of $B^{\rm sn}$ with the following existence assertion. There is a complete Hausdorff perfectoid Tate ring $P$ with continuous $G$-action, a topological embedding $A\to P$ identifying $A$ with the invariant ring, and an $A$-algebra map $B\to P$. The last map need neither be injective nor commute with $G$.

For sufficiency, extend the map to the Swan object $D$ by its universal property. The lifted action on $D$ has fixed ring $A$. For each $y\in D$ its orbit polynomial has coefficients in $A$ and splits in $P$, since the images of the elements $gy$ are roots with the required multiplicities. This is the input to the splitting theorem. For necessity take the uniform completion of $D$ itself.

This canonical target has a stronger property. Every map from $B$ to a complete Hausdorff perfectoid Tate ring continuous on $A$ extends uniquely to a continuous map out of $P$. Indeed a map on $D$ preserves the integral lattice, since its image is integral over a subring of the power-bounded elements. Powers of the image of the base pseudo-uniformizer then give continuity. Separated completion gives the extension and density gives uniqueness there. See [extend_swan](../../LocalPerfectoid/Questions/Q20/ContinuousSwan.lean) and [statement_iff_universal](../../LocalPerfectoid/Questions/Q20/SwanBoundary.lean).

Take $I=\overline{\sqrt{dA}}$. Applying this to $B/\sqrt{IB}$ yields a perfectoid $P_0$ with fixed ring $A/I$ under the induction hypothesis. For every perfectoid target, maps out of $B$ killing $d$ and continuous on the base kill $\sqrt{IB}$ by reducedness and closedness of the scalar kernel. They therefore extend uniquely to $P_0$. This is [closed_target](../../LocalPerfectoid/Questions/Q20/ClosedTarget.lean), also for an arbitrary presentation of the reduced fibre. Theorem [finite_iff_lift](../../LocalPerfectoid/Questions/Q20/LiftTarget.lean) now requires only construction of a target over $A$ given this universal target over $A/I$ and étaleness off $d$.

### Constructing the map to the boundary

Use the notation of Section 38. The product of bounded sections in [BoundaryProduct](../../LocalPerfectoid/Questions/Q20/BoundaryProduct.lean) uses the supremum norm, allowing zero rings as factors. A scaled unit and a power-multiplicative norm give the integral Frobenius test, both for this product and for the quotient by null sequences. The quotient test uses the eventual bound at every real number strictly above the quotient norm. This avoids assuming that an integral representative exists at exactly the quotient norm. [Corona.of_perfectoid](../../LocalPerfectoid/Questions/Q20/GluedPerfectoid.lean) applies this to perfectoid factors at a common scale $c$ with $\|p\|\le c^{2p}$.

The coefficients of one monic equation bound the images of each element uniformly over all shells by [BoxBound](../../LocalPerfectoid/Questions/Q20/BoxBound.lean). In the boundary quotient $d$ goes to zero since its norms tend to zero. The extension property gives $\theta:P_0\to E_*$. Two maps to the corresponding quotient for intersections agree by uniqueness after checking them on $B$. The same argument, applying the action on the source or on the target, proves equivariance. This is [to_boundary](../../LocalPerfectoid/Questions/Q20/ToBoundary.lean).

[glued.perfectoid](../../LocalPerfectoid/Questions/Q20/GluedPerfectoid.lean) proves the Frobenius test for the closed subring of the product cut out by the overlap and boundary equations. It uses the correction from Section 38. [GluedAction](../../LocalPerfectoid/Questions/Q20/GluedAction.lean) gives its continuous action.

### Surjectivity onto the fixed ring in the Laurent shell argument

Write \(E_i\) for the base shell rings, \(F_i\) for their intersections
and \(Z\) for the closed base. The two sides of the Laurent cut at
index \(i\) have rings \(U_i,V_i\). In `ShellPrefix`, `PrefixMaps.step`
glues the union through index \(i\) to the next shell. The finite
prefix lemma iterates this operation without estimates. The remaining
data in `BaseCuts` express contractive restrictions, ordinary gluing
on the pair \(U_i,V_i\), and the single analytic estimate that a
discrepancy \(w\in F_i\) splits with both norms at most \(M\|w\|\),
where \(M\) is independent of the cut.

For a matching family \(x_i\to0\) in norm, extend the prefix through
\(i\) to \(u\in U_i\). Its discrepancy from zero on the inner side
has norm at most \(\|x_i\|\). Split this discrepancy as the difference
of \(r\in U_i\) and \(s\in V_i\). Then \(u-r\) and \(-s\) glue to
\(b_i\in A\). On every early shell the error is bounded by
\(M\|x_i\|\), and on every later shell and on the closed base the
norm of \(b_i\) itself is bounded by this same quantity. Ultrametricity
therefore gives simultaneous approximation to arbitrary accuracy.

The assumption `DetectsNorm` says that the norm on the base is the
supremum over all shells and the closed base. Approximations of
accuracies tending to zero are then Cauchy in the complete base, and
the limit has the prescribed values. This is `BaseCuts.glue_zero`
in `ShellGlobal`. It includes uniqueness and allows zero rings among
the pieces.

In `ShellFixed`, project a fixed section of the target to the closed
fibre, lift the corresponding fixed scalar to \(A\), and subtract it.
The remaining shell values come from base sections. They agree on
overlaps because the maps on overlaps are injective. Their norms
tend to zero by the boundary condition and preservation of shell norms.
Apply the preceding result and add back the closed-fibre lift.
The proof of `Projection.invariant` uses no averaging.

`GluedProjection` and `GluedFixed` apply this argument to the actual ring
of pairs from `BoundaryPullback`. The maximum norm on this ring is
detected by the coordinates. When the boundary component vanishes,
the shell family has zero class modulo null sequences by construction.
The theorem `glued.fixed` gives the global isometry and the invariant
property. The analytic single-cut data and isometries of the base
pieces still have to be supplied by the intended geometric construction.

### Combined theorem

The theorem [target_of_cuts](../../LocalPerfectoid/Questions/Q20/TargetCuts.lean) combines the construction, action, topology, Frobenius argument and assertion about the fixed ring. It assumes a family of local rings and maps, finite Laurent gluing on the base, detection of the base norm, isometric scalar embeddings, contractive equivariant restrictions, perfectoidness of the shell, overlap and boundary extensions, a common scale, the vanishing of $d$ in the limit of the shell norms, the boundary extension property, and the indicated bounds on $p$, the one-cut splitting and the weights. It constructs the global perfectoid target. In particular it does not take a map $\theta$ or a splitting for an infinite family of discrepancies as input.

What remains for Section 38 is to supply these local hypotheses for the rational domains there. In particular, the use of finite étale almost purity in forming the extension rings on the open stratum remains external to the Lean proof.

## 41. Uniform Laurent estimates and the actual correction weights

### Normalization

Choose any $0<c<1$. Theorem [finite_iff_normal](../../LocalPerfectoid/Questions/Q20/NormalLift.lean) allows us to use a power-multiplicative ultrametric norm such that $\|\pi x\|=c\|x\|$, $\|p\|\le c^{8p}$ and $d\in A^\circ$. This norm induces the original uniformity. Take the third successive $p$-power root of a parameter with $p$-th power dividing $p$. The inequality $p^3\ge8$ includes the case $p=2$. Multiply the cut by an appropriate power of this new unit. The ideal, the open condition and the universal extension property on the closed quotient are unchanged. Zero rings are allowed. [ShellNorm](../../LocalPerfectoid/Questions/Q20/ShellNorm.lean) uses the spectral construction of Problem 2. [NormTransfer](../../LocalPerfectoid/Questions/Q20/NormTransfer.lean) proves that continuous ring maps preserving the parameter contract norms and topological embeddings preserving it are isometric.

### An arbitrary Laurent cut

Take $f$ in a complete perfectoid Tate ring. On the inside $f$ is power bounded, on the outside $f$ is a unit with power-bounded inverse, and on the intersection both conditions hold. Use completed localizations characterized by the corresponding mapping properties. [universal_cut](../../LocalPerfectoid/Questions/Q20/LaurentExact.lean) identifies the resulting diagram with the standard Laurent cover and gives strict exactness.

Theorem [integral_cut](../../LocalPerfectoid/Questions/Q20/LaurentTransfer.lean) shows that multiplying a power-bounded class on the intersection by the image of any topologically nilpotent scalar makes it a difference of two power-bounded sections. The proof replaces the defining ratio by one with compatible roots preserving the inequalities in the relevant targets. It transfers the integral splitting back by the universal property of the overlap. No compatible roots of $f$ in the base are needed.

With the common scale $c$, [norm_cut](../../LocalPerfectoid/Questions/Q20/LaurentTransfer.lean) gives the bound $c^{-2}\|y\|$ on both lifts of $y$. [baseCuts](../../LocalPerfectoid/Questions/Q20/LaurentBase.lean) uses this bound for the full base cuts. [prefix_split](../../LocalPerfectoid/Questions/Q20/LaurentPrefix.lean) applies it on the union through the next shell and restricts the outside section to the earlier shells. With the inside listed first the input is $-y$, because the desired adjacent difference has the outside first. The theorem weakens the bound to $c^{-3}\|y\|$ to use the constants of Section 38.

### Relative approximation and weights

For any integral perfectoid ring $O$, $d\in O$ and nonnegative $m,n$, [relative](../../LocalPerfectoid/Questions/Q20/RelativeApproximation.lean) produces a single $z\in O$ such that every map $\rho$ from $O$ into the unit ball of a power-multiplicative ultrametric normed ring with $\|p\|<1$ satisfies
\[
 \|\rho(d)-\rho(z)^{p^n}\|
 \le \|p\|\max(\|\rho(d)\|,\|p\|^m).
\]
The proof applies the integral perfectoid approximation theorem to a valuation attaining the norm of the difference. This gives the same $z$ on all the shells.

Write $n_i=p^{e_i}$ with $n_{i+1}\ge 6n_i$. On overlap $i$, assume the norm of $d$ is at most $c^{n_i}$ and its inverse has norm at most $c^{-n_i}$. Use $n=e_i$ and $m=n_i+n_{i+1}$ in the approximation theorem. The error on each of overlaps $i$ and $i+1$ is strictly smaller than its corresponding radius. The Neumann series and power multiplicativity give an inverse of the weight on overlap $i$ of norm at most $c^{-1}$. On overlap $i+1$ the weight has norm at most $c^6$. This is [weights](../../LocalPerfectoid/Questions/Q20/ShellWeights.lean).

Thus the product of the splitting bound $c^{-3}$, the inverse weight bound $c^{-1}$ and the leakage bound $c^6$ is $c^2<1$. At root precision $c^6$ the correction costs at most $c^2\le c$. The bound $\|p\|\le c^{8p}<c^{6p}$ supplies the strict inequality in the Frobenius step. The combined [of_radii](../../LocalPerfectoid/Questions/Q20/ShellRadii.lean) concludes the uniform completion theorem for the algebra with these local data.

### Detecting the base lattice

For $n_i$ tending to infinity, [the rational annuli](../../LocalPerfectoid/Questions/Q20/ShellLocus.lean) cover every continuous valuation not killing $d$, including higher ranks. At points killing $d$, the support contains the closed radical of $(d)$ and the valuation passes to the closed quotient. At other points it lifts to a valuation on the corresponding completed rational section ring. Testing $\pi x^m$ for every $m$ proves [detection of power boundedness](../../LocalPerfectoid/Questions/Q20/ShellPB.lean). With common normalized units, [ShellDetect](../../LocalPerfectoid/Questions/Q20/ShellDetect.lean) upgrades this to detection of the norm.

### Scalar extensions over the open stratum

Let \(A\) be a complete Hausdorff perfectoid Tate ring, \(p \mid d\) in
\(A\), and \(S\) any commutative \(A\)-algebra in which \(d\) is
invertible. All positive integers are invertible in \(S\). Indeed \(p\)
is a factor of the unit \(d\). Induct on the positive integer \(n\).
If \(p\mid n\), factor off \(p\). Otherwise \(n\) is already invertible
in \(A^\circ\) by the integral perfectoid unit lemma, hence also in
\(S\). The proof allows \(S=0\) and requires no topology on \(S\).

Suppose \(B\) has an action of a finite group \(G\) by \(A\)-algebra
automorphisms and \(A\hookrightarrow B\) identifies \(A\) with the
invariants. The group trace on \(B\) takes values in \(A\). After
extension to \(S\), division by \(\#G\) gives a retraction of
\(S\to S\otimes_A B\). Its composite in the opposite order is the
averaging projector. Thus this map is injective and identifies \(S\)
with the invariants after base change. In particular this applies
to every shell and to every overlap, including empty ones. Flatness
of scalar extension is unnecessary.

Given a map \(S\to T\) of the base charts, the induced map on the
tensor products acts on the first factor. Consequently it is equivariant
for any choices of the two actions satisfying
\(g(s\otimes b)=s\otimes gb\). The restrictions from \(B\) agree on
both sides of every overlap because both send \(b\) to \(1\otimes b\).

The module `OpenOrder` proves the unit lemma and the individual
fixed-ring result. The module `OpenChange` gives functoriality and
equivariance. The modules `OpenPieces` and `OpenCuts` assemble these
for families and for adjacent cuts, respectively.

[OpenTopology](../../LocalPerfectoid/Questions/Q20/OpenTopology.lean) gives continuity of the actions and tensor restriction maps, and the topological embedding of the base in each finite chart by a continuous linear retraction.

Sections 42 and 43 assemble the rational charts and prove the finite étale theorem on the open stratum. The radius theorem does not assume any solution to the global gluing problem.

## 42. Reduction to the perfectoidness part of almost purity

Fix $p$ prime. Let $A$ be any complete Hausdorff perfectoid Tate ring at $p$, and let $B$ be a Swan-seminormal integral $A$-algebra. Its uniform completion is perfectoid. In particular this applies to the Swan seminormalization of every finite algebra. No restriction on $p$-torsion in $A$ or $B$ is necessary.

The finite étale assertion used here is [Scholze, *Étale cohomology of diamonds*, Theorem 6.1(i)](https://arxiv.org/pdf/1709.07343#page=26). We use just the assertion that a finite étale algebra with its finite module topology over a perfectoid Tate ring in which $p$ is invertible is perfectoid. This is the precise content of [EtaleAscent](../../LocalPerfectoid/Questions/Q20/OpenEtale.lean), with completeness and separatedness explicit. We do not use almost finite projectivity of the integral lattice or tilting of covers. [EtaleReduction.lean](../../LocalPerfectoid/Questions/Q20/EtaleReduction.lean) proves both the implication to the displayed generality and the converse from the finite case. The reduction is verified in Lean independently of the cited theorem. Section 43 supplies this theorem in Lean.

### The specialization of the gluing argument

Apply the trace-minor induction of Section 39 and use the perfectoid target formulation of Section 40. At the lifting step we have a finite algebra over the fixed ring, a closed target and an element $d\in pA$ such that the algebra becomes étale after every base change inverting $d$. Use a pseudo-uniformizer $\pi$ such that $\pi^{8p}$ divides $p$ in $A^\circ$. Multiplication of $d$ by a sufficiently high power of $\pi$ makes it power bounded, without changing the closed ideal or the étaleness requirement. Normalize the spectral norms with scale $1/2$. Put $e_i=3i$ and $n_i=p^{e_i}$. Then $6n_i\le n_{i+1}$ even at $p=2$.

Take $U_i=\{|\pi|^{n_i}\le |d|\}$ and $V_i=\{|d|\le |\pi|^{n_i}\}$. The pieces are $E_0=U_0$ and $E_{i+1}=U_{i+1}\cap V_i$, with overlaps $F_i=U_i\cap V_i$. Here and below the same symbols denote the corresponding completed section rings. [RegionCuts](../../LocalPerfectoid/Questions/Q20/RegionCuts.lean) constructs the gluing maps of the base using the universal properties of the completed rational localizations. It proves norm detection together with the closed quotient, using all ranks. [RegionValues](../../LocalPerfectoid/Questions/Q20/RegionValues.lean) proves that $d$ tends to zero on the pieces, and on $F_i$ the bounds on $d,d^{-1}$ are respectively $2^{-n_i},2^{n_i}$. Empty pieces cause no exception.

Use the actual scalar extensions by the finite algebra on $U_i,E_i,F_i$. All invert $d$, hence also $p$. This is where the external theorem applies. [LaurentTensorCut](../../LocalPerfectoid/Questions/Q20/LaurentTensorCut.lean) transports the three universal properties in the finite module topologies. Splitting at the cut of $U_{i+1}$ into $U_i$ and $E_{i+1}$, then restricting from $U_i$ to the preceding pieces, gives the [integral prefix splitting](../../LocalPerfectoid/Questions/Q20/RegionPrefix.lean). Its cost is a single factor $\pi$, independent of the prefix length. Scaling and equipping these rings and the given closed target with their normalized norms gives [the tensor product target](../../LocalPerfectoid/Questions/Q20/TensorTarget.lean). [CanonicalTarget](../../LocalPerfectoid/Questions/Q20/CanonicalTarget.lean) puts these choices into the radius theorem of Section 41.

Thus finite étale ascent supplies the lifting step. The trace induction proves the finite case, and testing one monic equation at a time gives the result for arbitrary integral Swan-seminormal algebras by the generation theorem. Conversely a finite étale algebra is Swan-seminormal over a perfectoid Tate base. The comparison of its uniform completion with the finite module topology gives ascent from the finite case. This proves `finite_iff_etale` and `perfectoid_of_etale_ascent`.

## 43. The unconditional Lean theorem

[ScottishTwenty.perfectoid_finite_etale](../../LocalPerfectoid/Questions/Q20/SwanGeneral.lean) proves ascent of perfectoidness in the finite module topology for any finite étale algebra over a complete Hausdorff perfectoid Tate ring. In particular it supplies `EtaleAscent p` in Section 42. There is no hypothesis that $p$ be a unit in this new proof.

The [proof of ascent](../Problem20Etale.md) starts with a finite list of monic polynomials over $A^\circ$ obtained by scaling generators. It constructs an [André cover](../../LocalPerfectoid/Questions/Q20/AndreCover.lean) splitting them and faithfully flat on every nilpotent thickening of the special fibre. The [split-generator theorem](../../LocalPerfectoid/Questions/Q20/AfterSplitting.lean) gives perfectoidness upstairs. The comparison of the two images of an approximate root in the tensor square, followed by faithful flatness modulo one sufficiently high power of the parameter, gives an approximate root downstairs. This proof uses the earlier split case of the Swan question. It is independent of the trace induction and of the general Swan theorem.

[ScottishTwenty.swan_finite](../../LocalPerfectoid/Questions/Q20/SwanGeneral.lean) now applies the implication from Section 42 to the concrete Swan seminormalization. The stronger `LocalPerfectoid.ScottishBook.problem20` applies to every integral Swan-seminormal algebra. The [general challenge](../../LocalPerfectoid/Questions/Q20/Challenge.lean) spells out the square-cube condition, the lattice, uniformity before completion and perfectoidness after separated completion. [ScottishBook.Question20.general](../../LocalPerfectoid/Questions/Q20/Solution.lean) proves that exact statement. The earlier splitting and characteristic-$p$ targets are retained.

## 44. The ordinary module topology

[The conductor argument](../Problem20Ordinary.md) proves the equivalence of perfectoidness and Swan seminormality for every finite algebra with Hausdorff module topology over a complete Hausdorff perfectoid Tate ring. This strengthens the forward construction of Section 43 in that setting. The same note gives a separate ordinary completion result when $p$ vanishes in the target, allowing a non-Hausdorff module topology.

## 45. An ordinary completion criterion

The [unramified criterion](../Problem20Unramified.md) covers arbitrary finite algebras over complete Hausdorff perfectoid Tate rings. In the reduced case the ordinary separated completion is perfectoid if and only if every algebraic fibre is reduced. Consequently the remaining issue for finite Swan algebras with non-Hausdorff module topology is algebraic.

## 46. Absolutely integrally closed bases

[Algebraic unramifiedness](../Problem20Unramified.md#absolutely-integrally-closed-bases) holds for finite Swan-seminormal algebras over arbitrary absolutely integrally closed commutative rings. In particular it resolves the ordinary completion question for finite Swan algebras over absolutely integrally closed perfectoid Tate rings even without separatedness.

## 47. Automatic projectivity

For a finite algebra of finite presentation over a complete Hausdorff perfectoid Tate ring, [Swan seminormality is equivalent to étaleness](../../LocalPerfectoid/Questions/Q20/FiniteSwan.lean). The [proof](../Problem20FinitePresentation.md) establishes automatic separatedness for reduced targets, then obtains projectivity by approximating relations by products of relations. No topology on the target or flatness hypothesis is needed. In particular every finitely generated radical ideal of the base is idempotent.

For a perfectoid base which is a bounded product of normed fields with elements $u_i$ satisfying $1<\lVert u_i\rVert\le C$ uniformly, [ordinary completion](../../LocalPerfectoid/Questions/Q20/FiniteSwan.lean) works for every finite Swan algebra. This uses divisibility at all primes and allows infinitely many relations. The [DVR test](../../LocalPerfectoid/Questions/Q20/ArcDVR.lean) gives a conditional obstruction over general bases. The [radical ideal theorem](../Problem20Radical.md) excludes the premise.

## 48. Arbitrary integral fibres and ordinary finite completions

The [fibre theorem](../Problem20Fibres.md) applies to every integral Swan algebra. All its field-valued fibres are reduced. In the finite case this proves unramifiedness, hence perfectoidness for the ordinary separated completion, with no separation or finite presentation assumption. Conversely every reduced finite unramified algebra is Swan-seminormal by its perfectoid presentation and the [theorem on all reduced quotients](../Problem20Radical.md#swan-seminormality-of-every-reduced-quotient).

## The topology on an infinite seminormalization

The [rank-two example](../Problem20Double.md) shows why finiteness of the Swan algebra matters. For a reduced finite free algebra of rank two the Swan seminormalization can have Hausdorff module topology with no countable neighbourhood basis. Its ordinary separated completion is then not a Huber ring, whereas its uniform completion is perfectoid. Lean proves this for every prime in both characteristics. The choice of ordinary topology here is Mathlib's `moduleTopology` over the original base.
