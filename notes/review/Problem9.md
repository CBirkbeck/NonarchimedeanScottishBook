# Problem 9. A counterexample for nonanalytic Huber pairs

**Historical draft.** The [verified solution](../Problem9Lean.md) uses real and complex coefficients. This characteristic-two construction is informal.

**Proposed counterexample.** There is a complete stably uniform Huber pair $(A,A)$ over $\mathbf F_2$ such that its finite étale extension $(B,B)$ obtained by extending constants to $\mathbf F_4$ is not stably uniform. Both rings have the adic topology of a principal ideal $(\pi)$. This gives a proposed negative answer to the [original Question 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The example depends on the nonanalytic locus. It leaves the Tate case separate.

Here uniform means that the power-bounded elements form a bounded set. Stable uniformity requires uniformity after every completed rational localisation. These are the general Huber-pair conventions of the question. The construction below uses neither a Banach norm on the Huber ring nor the stronger condition of being a Tate ring.

## 1. A module that detects the new denominator

Let $k=\mathbf F_2$, $k'=\mathbf F_4=k(\alpha)$, and put

$$
 X=x+\alpha y,\qquad Y=x+\alpha^2 y.
$$

These are independent variables over $k'$, interchanged by the nonidentity element of $\operatorname{Gal}(k'/k)$. Write $R_*=k[[x,y]]$, $S_*=k'[[X,Y]]=k'[[x,y]]$. Define

$$
 P=k'((Y))/k'[[Y]],\qquad M=P[[X]]=\prod_{i\ge0} P X^i.
$$

The ordinary convolution action makes $M$ an $S_*$-module. Every element of $P$ is killed by a power of $Y$, and multiplication by every nonzero series in $k'[[Y]]$ is surjective on $P$. Multiplication by $X$ on $M$ is injective and its cokernel is $P$.

**Lemma.** For every $a\in R_*$, the map $M\to M[1/a]$ is surjective.

*Proof.* For $a=0$ the target vanishes. Write $a=X^e b$ with $X\nmid b$. Multiplication by $b$ is surjective on $M$, by solving coefficient by coefficient in $X$ using surjectivity of $b(0,Y)$ on $P$. If $e=0$, this proves the assertion. If $e>0$, conjugation implies $Y\mid a$, hence $Y\mid b$. Thus $X$ is invertible on the module $M[1/b]$. Indeed, after inverting $b$, its kernel remains zero and its cokernel $P[1/b]$ vanishes. It follows that $M[1/a]=M[1/b]$ canonically. This too is a quotient of $M$. $\square$

Over $k'$ the map $M\to M[1/X]$ is not surjective, as witnessed by $u/X$ for any $u\notin XM$.

## 2. The complete rings

Let $R=R_*[[\pi]]$ and $S=S_*[[\pi]]$, both with their $\pi$-adic topology. Set

$$
 M_l=M[\pi]/\pi^l M[\pi]\quad(l\ge1),\qquad
 N=\{(m_l)\in\prod_{l\ge1}M_l:\ \forall r\ge1,\ m_l\in \pi^r M_l
                       \text{ for all but finitely many }l\}.
$$

Use the $R$-module structure obtained by restricting the coordinatewise $S$-action. Then $N$ is the separated $\pi$-adic completion of the direct sum of the $M_l$. Indeed the sequences lying coordinatewise in $\pi^r M_l$ are exactly $\pi^r N$, by shifting the coefficients down by $r$. Consequently $N/\pi^rN=\bigoplus_l M_l/\pi^rM_l$, and passage to the inverse limit recovers $N$.

Form the square-zero extensions

$$
 A=R\ltimes N,\qquad B=A\otimes_k k'= S\ltimes (N\otimes_k k').
$$

Here $(r,m)(s,n)=(rs,rn+sm)$. Both rings are separated and complete for the $\pi$-adic topology, since $B$ is finite free over $A$. Their whole rings are bounded open rings of definition and may serve as their plus rings. The map $(A,A)\to(B,B)$ is finite étale by base change from the finite separable field extension $k'/k$. The topology on $B$ is its finite-module topology, and the integral closure of $A$ in $B$ is all of $B$.

There are nonanalytic points, for instance the trivial valuations obtained by quotienting by the square-zero ideal and then by $(\pi,x,y)$. In particular neither ring is Tate.

## 3. A test for completed charts

A rational localisation of a $\pi$-adic pair $(C,C)$, with denominator $h$ and numerators $a_1,\dots,a_s$ generating an open ideal together with $h$, is the separated completion of

$$
 J=C[1/h],\qquad D=C[a_1/h,\dots,a_s/h]\subset J,
 \qquad\text{with neighbourhoods }\pi^rD.
$$

One has $\pi^d/h\in D$ for some $d\ge1$ by openness. In particular each element of $J$ is carried into $D$ by a power of $\pi$. We use the image of $C$ when writing $D$, even if localisation kills elements of $C$.

Write $D'$ for the closure of $D$ in $\widehat J$. This is an open bounded subring, and its preimage in $J$ is precisely $D$, since the discrete quotient $J/D$ is unchanged by separated completion. More generally the closures of the $\pi^rD$ form a neighbourhood basis.

* If $E\subset\widehat J$ is bounded, then $\pi^n E\subset D'$ for some $n$. Indeed some neighbourhood $V$ satisfies $VE\subset D'$, and $\pi^n\to0$.
* Conversely if $\pi^n E\subset D'$, multiplication by $E$ sends the closure of $\pi^{n+r}D$ into the closure of $\pi^rD$, so $E$ is bounded.

To prove uniformity it therefore suffices to bound by one fixed $n$ the denominators of those $z\in J$ satisfying

$$
                 \exists d\ge0\quad\forall m\ge0,\qquad \pi^d z^m\in D. \tag{1}
$$

More precisely one must show $\pi^n z\in D$ for all such $z$. For a power-bounded $w\in\widehat J$, choose $z\in J$ whose image differs from $w$ by an element of $D'$. Its image is power-bounded, since $D'$ is bounded and power-bounded elements form a subring. Applying the first observation to its powers and taking preimages gives (1). The fixed bound for $z$ gives $\pi^n w\in D'$, as desired.

## 4. All rational localisations of A are uniform

Write $h=(g,\nu)$ and $a_i=(f_i,\mu_i)$. If $g=0$, localisation gives the zero ring. Otherwise, as $h$ and $g$ differ by a square-zero element, inverting either inverts both, and

$$
 J=R[1/g]\ltimes N[1/g],\qquad D_0=R[f_i/g:1\le i\le s].
$$

We claim $D=D_0\ltimes N[1/g]$.

First, for each $l$, $M_l\to M_l[1/g]$ is surjective. Its cokernel modulo $\pi$ vanishes by the lemma applied to $g\bmod\pi$, since localisation commutes with reduction. The cokernel is killed by $\pi^l$, so vanishes. This applies even when $g\bmod\pi=0$.

Now take $m/g^j\in N[1/g]$, and choose $d\ge1$ with $\pi^d/h\in D$. Write $m=m'+\pi^{dj}m''$ where $m'$ has finite support. Then

$$
 (0,m/g^j)=(0,m'/g^j)+(\pi^d/h)^j(0,m'')
$$

belongs to $D$, using the preceding surjectivity for $m'$ and the fact that the square-zero ideal annihilates itself. Only finitely many coordinates of $m'$ occur, so one power of $g$ clears all the componentwise localisation equalities. The projection of $D$ to $R[1/g]$ is exactly $D_0$, proving the claim.

Finally $D_0$ is a domain of finite type over the complete Noetherian local ring $R$. Here the algebraic fact that $R$ is complete local for its maximal ideal is independent of our choice of Huber topology. Its normalisation $\widetilde D_0$ in its fraction field is finite over $D_0$, since such a domain is Nagata. See the [Stacks Project, Section 29.18](https://stacks.math.columbia.edu/tag/0359) and [Lemma 29.55.11](https://stacks.math.columbia.edu/tag/035S).

For $z$ satisfying (1), write $b$ for its projection to $R[1/g]$. Then $D_0[b]\subset\pi^{-d}D_0$ for some $d$, so is finite over $D_0$ by Noetherianity. Therefore

$$
 b\in \widetilde D_0\cap D_0[1/\pi].
$$

This intersection is a finite $D_0$-module too. Clearing denominators of a finite generating set gives a single $n$ with $\pi^n b\in D_0$ for every such $b$. As the full square-zero summand is already in $D$, this proves the fixed bound of Section 3. Thus $A$ is stably uniform.

## 5. A nonuniform rational localisation of B

Use denominator $X$ and numerator $\pi$. This is a rational chart since the numerator alone generates an open ideal. We obtain

$$
                    J=B[1/X],\qquad D=B[\pi/X].
$$

For each $l\ge1$ the map $N\otimes_k k'\to M_l$ sending $m\otimes c$ to $c\,m_l$ is a surjective $S$-linear map. Hence we may project the algebraic chart to

$$
 (S\ltimes M_l)[1/X],\qquad D\longmapsto (S\ltimes M_l)[\pi/X].
$$

Choose $u=[Y^{-1}]\in P$ as a nonzero constant series in $M$, so $u\notin XM$. Let $w_l\in N\otimes_k k'$ project to the constant $\pi$-coefficient $u\in M_l$, and put $z_l=(0,w_l)/X^l\in J$. These elements are square-zero and remain power-bounded in the completed chart.

For $L\ge0$, take $l=L+1$. We have $\pi^L z_l\notin D$. Indeed the square-zero part of the projected model consists of finite sums of $(\pi/X)^j m_j$ with $m_j\in M_l$. Its coefficient at $\pi^L$ lies in $X^{-L}M\subset M[1/X]$. But the corresponding coefficient of the projection of $\pi^L z_l$ is $X^{-L-1}u$, which does not lie there because $X$ acts injectively on $M$ and $u\notin XM$.

Since the preimage of the closed model in the separated completion is $D$, this obstruction persists in the completed rational localisation. No fixed $\pi^L$ carries all these power-bounded elements into the closed model, so the chart is not uniform. Therefore $B$ is not stably uniform. $\square$

## Scope of the example

The result addresses the unrestricted Huber-pair question. It uses a square-zero module with dense $\pi$-power torsion of unbounded exponent. On any rational chart where $\pi$ becomes invertible, that dense torsion disappears under separated completion. The problematic chart above allows $\pi$ to vanish. Restricting to Tate or analytic Huber pairs therefore changes the problem materially.
