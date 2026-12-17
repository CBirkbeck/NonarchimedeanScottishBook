# Problem 18. A trace criterion on finite levels

**Conclusion.** There is a necessary and sufficient ramification test for the completed total space of a local system, using auxiliary finite étale algebras of degree just $p$. The main version applies to faithfully finite étale towers of uniform affinoids with the spectral topology. The criterion uses neither Sen operators nor a perfectoid base. It is a criterion in terms of trace ideals on the levels of the tower. It is not a classification in terms of the image of the monodromy representation alone.

**Scope of the formal proof.** [EighteenTower.lean](../LocalPerfectoid/Questions/Q18/EighteenTower.lean) proves the equivalence for the spectral completion of any tower with power-multiplicative norms and compatible isometric embeddings with dense union, over a field. [Completion.lean](../LocalPerfectoid/Questions/Q18/Completion.lean) constructs that completion, and [Affinoid.lean](../LocalPerfectoid/Questions/Q18/Affinoid.lean) proves that finite injective transitions between the spectral affinoid levels are automatically isometric. The test on the right uses only the rings of the levels and the transition maps. [EighteenEtale.lean](../LocalPerfectoid/Questions/Q18/EighteenEtale.lean) proves finite freeness and étaleness of the auxiliary algebras. The frame construction below treats representations of the étale fundamental group of a connected affine scheme. The specific formulation in Section 4 and the discussion of Sen operators are in prose. The [general test on the original stages](Problem18Adic.md#tests-on-the-original-stages-of-arbitrary-towers) covers nonuniform complete Hausdorff Tate pairs, including transition maps with kernels.

## From a representation to the analytic tower

[FrameSet.lean](../LocalPerfectoid/Questions/Q18/FrameSet.lean) and [Galois.lean](../LocalPerfectoid/Questions/Q18/Galois.lean) start with a geometric point of a connected affine scheme $\operatorname{Spec} A$ and a continuous representation of its étale fundamental group on $\mathbf Z_p^d$. The frame sets are $\mathrm{GL}_d(\mathbf Z/p^{n+1})$, with the left action of monodromy. Reduction maps are surjective. The Galois equivalence realizes them as a tower of finite étale algebras with faithfully flat transitions, including when the covers are disconnected.

[Huber.lean](../LocalPerfectoid/Questions/Q18/Huber.lean) equips these algebras with their natural finite module topologies over a complete Hausdorff uniform Tate base. When $p$ is invertible or zero, the trace test is necessary and sufficient for the perfectoidness of the completed union. For stably uniform bases the maps of adic spaces are finite étale surjections, for any choice of base plus ring. This uses the ascent theorem of Problem 9.

[Analytic.lean](../LocalPerfectoid/Questions/Q18/Analytic.lean) constructs the topology using the union of the power-bounded subrings and a pseudo-uniformizer at the first level. [Plus.lean](../LocalPerfectoid/Questions/Q18/Plus.lean) identifies the spectrum of the completion with the inverse limit for arbitrary compatible plus rings and descends each rational open. For frames the plus rings at finite levels are the integral closures of the chosen base plus ring. [Adic.lean](../LocalPerfectoid/Questions/Q18/Adic.lean) additionally proves the classification for the full subcategory of actual adic spaces over the base arising from globally finite étale Huber pairs. This gives the frame and trace results for representations of the automorphism group of the fibre functor on this category. See the [adic comparison](Problem18Adic.md) for the precise scope.

[System.lean](../LocalPerfectoid/Questions/Q18/System.lean) starts with sheaves of abelian groups on the finite étale site of the adic base and epimorphic transitions. The individual geometric fibres are required to be free of rank $d$ over $\mathbf Z/p^{n+1}$. It constructs the representation and proves representability of the frames. [EtaleSystem.lean](../LocalPerfectoid/Questions/Q18/EtaleSystem.lean) also starts on the full small étale site if each level admits a finite étale trivialization. See [the comparison](Problem18Adic.md) for the remaining descent question.

## 1. Statement in the usual tower convention

Write $A_i$ for the finite levels of the trivializing tower of a $\mathbf Z_p$-local system, for example the frame tower modulo $p^i$, or for the levels of any tower in [Kedlaya–Liu, Definitions 5.1.1–2](https://arxiv.org/pdf/1602.06899#page=109). Thus the $A_i$ are uniform affinoid Banach algebras over $\mathbf Q_p$, and the transition maps on spectra are surjective. Put $R_i=A_i^\circ$. Write $B$ for the completion of the direct limit in the spectral norm. The maps are isometric for these norms. The choices of plus rings do not affect the assertion.

**Theorem.** The total ring $B$ is perfectoid if and only if the following two finite-level conditions hold.

1. At some level $n$ there is a topologically nilpotent unit $\pi\in A_n$ such that $\pi^{2p+2}$ divides $p$ in $R_n$.
2. For every $i\ge n$ and $a\in R_i$, the degree-$p$ algebra
   $$
     C_{i,a}=A_i[Z]/(Z^p-\pi^{2p}Z-a)
   $$
   acquires, after pullback to some level $j\ge i$, an integral element $x$ with trace $\pi$ over $A_j$. Here integral means integral over $R_j$, equivalently power-bounded. Thus we are asking whether the trace ideal of the integral closure contains the fixed element $\pi$ after further pullback.

One can use the same test over a perfectoid field of characteristic $p$. In that case condition 1 is automatic, and the auxiliary algebras are of Artin–Schreier type. They are finite étale in both cases. Indeed $Z$ is integral, and the derivative is $-\pi^{2p}(1-(p/\pi^{2p})Z^{p-1})$ with $p/\pi^{2p}\in\pi^2 R_i$. The factor in parentheses is a unit by the geometric series. There is no occurrence of the completed infinite level in the two tests.

For a finite set of topological generators of $R_i$ over a coefficient ring on which Frobenius is already surjective modulo $\pi^p$, it suffices to test those generators, with a single common $j$ for that set. More generally one may use any set of generators of $R_i/\pi^p$ over such a coefficient ring. This follows from the sufficiency proof. Thus in good integral presentations the criterion requires just finitely many trace calculations at each stage.

## 2. The ring calculation

Let $B$ be any complete Hausdorff uniform Tate algebra over $\mathbf Q_p$, or such an algebra of characteristic $p$. Put $R=B^\circ$. We use the familiar description by Frobenius on $R/pR$ and a topologically nilpotent unit $w$ satisfying $w^p\mid p$ in $R$. In characteristic $p$ this is simply perfectness. See [Kedlaya–Liu, §3.3](https://arxiv.org/pdf/1602.06899#page=59). We first prove the criterion on $B$ itself.

**Integral traces.** For a finite free $B$-algebra $C$ and an element $v$ integral over $R$, the characteristic polynomial of multiplication by $v$ has coefficients in $R$. At every bounded multiplicative seminorm on $B$, pass to the completed algebraic closure of the corresponding residue field. Each eigenvalue satisfies the integral equation of $v$, hence has absolute value at most one. The claim follows from the spectral description of $R$. Conversely the characteristic polynomial suffices for integrality. The same argument works for a power-bounded $v$, by evaluating powers, and an integral element has bounded powers by its monic equation. In particular
$$
       \operatorname{Tr}(v)^p-\operatorname{Tr}(v^p)\in pR.                 \tag{1}
$$
In mixed characteristic, evaluate the quotient by $p$ at every seminorm and use the multinomial formula on the eigenvalues, counted with multiplicity. In characteristic $p$ the difference vanishes. We also use that $R$ is integrally closed in $B$.

**Necessity.** If $B$ is perfectoid, one can choose $\pi$ with $\pi^{2p+2}\mid p$. Indeed, starting from $w$ as above, choose $v$ with $v^p=w+pr$. Then $v^p=w(1+(p/w)r)$ is associated to $w$ in $R$ since $p/w\in w^{p-1}R$. Repeating twice starting at $w$ produces $\pi$ with $\pi^{p^3}\mid p$, and $p^3\ge 2p+2$.

Fix any such $\pi$. Given $a\in R$, choose $b,c\in R$ with $b^p\equiv a$ and $c^p\equiv b$ modulo $p$. In $C=B[Z]/(Z^p-\pi^{2p}Z-a)$ let $z$ be the class of $Z$ and let $D$ be the integral closure of $R$. Then
$$
   r=(z-b)/\pi^2,\qquad r^p\in z+(p/\pi^{2p})D\subset z+\pi^2 D.
$$
Indeed, $(z-b)^p\equiv z^p-b^p\equiv\pi^{2p}z\pmod{pD}$. In particular $r$ is integral. Also $s=r-c$ satisfies $s^p\in\pi^2D$, since $z-b=\pi^2r$. Consequently
$$
    x_0=\frac{s^{p-1}}{\pi}
       =\frac{(z-b-\pi^2c)^{p-1}}{\pi^{2p-1}}\in D.
$$
Its $p$th power is integral since $2(p-1)\ge p$.

The basis $1,z,\ldots,z^{p-1}$ gives $\operatorname{Tr}(1)=p$, $\operatorname{Tr}(z^k)=0$ for $1\le k<p-1$ and $\operatorname{Tr}(z^{p-1})=(p-1)\pi^{2p}$. These follow either by the companion matrix or by Newton sums. Thus
$$
   \operatorname{Tr}(x_0)=
   \pi\left((p-1)+\frac{p}{\pi^{2p}}(-b-\pi^2 c)^{p-1}\right).
$$
The parenthesis is a unit of $R$. Dividing $x_0$ by it gives the required $x$. This is an elementary substitute here for almost purity.

**Sufficiency.** Suppose $\pi$ and the trace witnesses exist. Given $a$ and $x$ of trace $\pi$ as above, (1) gives
$$
 \operatorname{Tr}(xz)^p
 \equiv \operatorname{Tr}(x^p z^p)
 \equiv a\operatorname{Tr}(x^p)
 \equiv a\pi^p\pmod{\pi^{2p}R}.
$$
For $d=\operatorname{Tr}(xz)/\pi$ one has $d^p\equiv a\pmod{\pi^pR}$. In particular $d\in R$. This proves surjectivity of Frobenius modulo $\pi^p$. If $a=d_0^p+\pi^p a_1$, repeat with $a_1$ and so on. For any $N$,
$$
      a\equiv \left(\sum_{k<N}\pi^k d_k\right)^p
        \pmod{pR+\pi^{pN}R}.
$$
In mixed characteristic take $N$ so large that $\pi^{pN}\in pR$. In characteristic $p$ take the convergent sum and get equality. This proves perfectoidness.

## 3. Why it is a test on finite stages

An element at a finite level is power-bounded in $B$ exactly when it is power-bounded at that level. The union of the $R_i$ is dense in $R$. In particular in mixed characteristic
$$
        \varinjlim_i R_i/p \ \xrightarrow{\sim}\ R/p.
$$
For necessity approximate the small unit $\pi$ chosen above by a finite-level element $\pi'$ so closely that $\pi'/\pi\in1+B^{\circ\circ}$. It is invertible at that level. Indeed approximate its inverse at a later finite level to error strictly less than one in the product, and use the geometric series there. At that level $p/(\pi')^{2p+2}$ is power-bounded. Replace $\pi$ by $\pi'$. Given $a\in R_i$, choose both $b,c$ at some later level by the displayed isomorphism. The proof constructing $x$ then takes place entirely at this finite level. In characteristic $p$, use approximations to $b,c$ modulo $\pi^{2p+2}$ instead, which suffice for both congruences. In that case $\pi$ can be chosen in the base field.

Conversely, every finite-level trace witness maps to one over $B$. The ring calculation proves that each $a$ in the dense union of integral levels is a $p$th power modulo $\pi^p$. Every residue class modulo $\pi^p$ has such a representative. If using generators, the image of Frobenius there is a subring since $p\in\pi^pR$. The same iteration proves the result.

## 4. General affinoid conventions

If the total ring is given with a topology other than the spectral completion, first require that it be uniform. Without uniformity it cannot be perfectoid. The test of Section 2 on that ring is exact, with no assumptions on the presentation. There is also a purely algebraic version for the completion of any directed union $A_*=\varinjlim A_i=R_*[1/p]$ with the $p^mR_*$ topology. The subring $R_*$ need not be normal. Put
$$
 D=\{x\in A_*:\ \exists d\ge0,\ p^d x^n\in R_*\ \text{for all }n\ge0\}.
$$
All of the following conditions use only the uncompleted ring.

* For some $M\ge0$, $p^MD\subset R_*$.
* There are $\pi,u\in D$ with $\pi^h\in pD$ for some positive $h$, and $\pi^{2p+2}u\equiv p\pmod{p^2D}$.
* For each $a\in D$, the free algebra $A_*[Z]/(Z^p-\pi^{2p}Z-a)$ contains an element whose characteristic polynomial has coefficients in $D$ and whose trace belongs to $\pi+pD$.

These conditions are again necessary and sufficient. To verify this, the closure $R_0$ of the image of $R_*$ is an open bounded subring of the completion, with preimage $R_*$, because $A_*/R_*$ is discrete. Hence $D$ is the preimage of the power-bounded subring, and that subring is the sum of the image of $D$ and $R_0$. The first condition is exactly uniformity. The second gives a topologically nilpotent unit with the required divisibility in the completion. The third gives integral elements there with trace $\pi$ times a unit of $R$, and sufficiency follows. For necessity approximate $\pi,p/\pi^{2p+2}$ closely by elements of $D$, obtaining the second condition. With this new $\pi$, approximate every integral trace witness by an element of the free algebra over $A_*$. Characteristic coefficients and trace are continuous polynomials in the coordinates. The requirements on them are open, being preimages of $R$ and $\pi+pR$ respectively, so the third condition follows.

The phrase “total space” in [Problem 18](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_18) is naturally read in light of the proposer's comment as the tower trivializing the local system. The criterion applies equally to full frame towers and to the connected monodromy tower when defined. If instead the finite levels literally parametrize *vectors*, the zero vector is a section at all levels. In the uniform convention the base ring is then a retract of the total ring. Perfectoidness descends to that retract by mapping the small unit and lifting roots along the section. Conversely every faithfully finite étale tower over a perfectoid ring has perfectoid completed direct limit by almost purity and passage to completed direct limits. Under that interpretation perfectoidness of the base is itself the criterion, and the proposer's field comment would not apply.

[The construction for vectors](../LocalPerfectoid/Questions/Q18/VectorBundle.lean) and the [prescribed total ring criterion](../LocalPerfectoid/Questions/Q18/TotalRing.lean) are verified. See [the comparison](Problem18Adic.md#a-prescribed-total-ring) for the hypotheses.

## 5. Relation to geometric Sen theory

[He](https://arxiv.org/abs/2407.14488) establishes a geometric Sen criterion giving stalkwise perfectoidness. [He on purity](https://arxiv.org/abs/2405.03886) gives a passage from valuation criteria to perfectoidness under hypotheses on integral models. [Bellovin, Cai and Howe, with He](https://arxiv.org/abs/2501.03974) characterize the abelian variety case. [Qiu and Yu](https://arxiv.org/abs/2609.08287) disprove necessity of everywhere surjectivity of the geometric Sen map. The present test uses the trace ideals of explicitly prescribed auxiliary covers. It applies also to singular bases, and does not imply a criterion purely in terms of Sen operators. The example in the separate note on Problem 21 explains why checking only perfectoidness of the completed residue fields cannot replace these trace tests.
