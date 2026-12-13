# Problem 30. Geometric witnesses and patching on Banach algebras

[Zavyalov’s question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30) concerns all local rings of a complete strongly noetherian Tate–Huber pair. The [ordinary annulus construction](Problem30Ordinary.md) proposes a negative answer in characteristic two. This note simplifies two steps and explains how the new Lean results apply. The [longer draft](Problem30.md) gives the definitions of the constrained algebras.

**Status.** The general implications below have Lean proofs. The construction of the proposed annulus as a complete strongly noetherian Tate ring with the prescribed coordinates still needs a Lean proof. Neither implication alone gives a counterexample to Problem 30.

## 1. Geometric coefficients on the original annulus

Let $A=A_{[a,b]}(0)$, $R=R_{[a,b]}(0)$ and $K_b=R_b(0)$ in the ordinary construction. Use the maximum of the endpoint Gauss norms on $R$ and the supremum of the component norms on $A$. Write $e:A\to R$ for the empty component, $\rho:A\to K_b$ for its restriction to $b$, and $d_i:A\to K_b$ for the restriction of the singleton component $\{i\}$. The Leibniz rule at $\rho$ follows by taking that component of a product.

One useful norm identity is
$$
     (\forall j,\ d_j x=0)\quad\Longrightarrow\quad
     \|x\|=\|e(x)\|.
$$
Indeed, restriction of a Laurent series to $b$ is injective, so all singleton components vanish on the whole annulus. For any larger nonempty index set $J$, remove one index $i$. On $[a,s_i]$ the component $x_J$ is the derivative $D_i x_{J\setminus\{i\}}$, hence zero by induction. Injectivity of restriction gives $x_J=0$ everywhere. Here it is essential that every threshold is above $a$.

For each $i$ choose integers $L>0,h$ with $s_i L<h<h+1<bL$. Such a pair exists by taking $(b-s_i)L>2$ and $h=\lfloor s_iL\rfloor+1$. Set
$$
    V_i=\pi^{-h-1}T^{-L},\qquad W_i=\pi V_i,\qquad
    v_{i,n}=\pi^{hn-\lceil s_i nL\rceil}u_{i,nL},
$$
using full graph lifts. These are the **existing** variables of the ordinary construction. The exponent of $\pi$ in $v_{i,n}$ is nonnegative. Thus $\|e(v_{i,n})\|\le1$, whereas $d_i(v_{i,n})=\rho(W_i)^{-n}$. Every other singleton derivative vanishes on $v_{i,n}$, and all vanish on $W_i$. Also $|\rho(V_i)|<1$.

Put $z_{i,n}=v_{i,n}W_i^n$. Then $d_j(z_{i,n})=\delta_{ij}$ and $|\rho(z_{i,n})|\le |\rho(W_i)|^n\to0$. For the crucial convergence on a rational neighbourhood, write
$$
  z_{i,n+1}-z_{i,n}
  =V_i^n\,\pi^n\left(v_{i,n+1}W_i-v_{i,n}\right).
$$
All singleton derivatives of the bracket vanish. By the norm identity its norm is bounded by $\|e(W_i)\|+1$, uniformly in $n$. The factor following $V_i^n$ consequently tends to zero on the whole annulus. The chart $|V_i|\le1$ contains the point, and the successive differences there tend to zero. Each sequence therefore gives a germ on its own chart. Evaluation in the dual numbers detects its nonzero $i$-th coefficient and kills all the preceding germs. This gives a strict ascending chain of ideals in the stalk.

The same variables have $\|v_{i,n}^2\|\le1$, since all derivatives of a square vanish in characteristic two. Their norms are unbounded by the lower bound $|\rho(W_i)|^{-n}$. This proves nonuniformity even though the ring is a domain in the proposed construction.

In [ThirtyConstruction.lean](../../LocalPerfectoid/ThirtyConstruction.lean), `Coordinates` records only the maps, pointwise inequalities and identities on the base algebra. The proofs of `Coordinates.not_noetherian` and `Coordinates.not_uniform` construct the sequences and establish the estimates. The former uses the actual stalk of the structure presheaf through [ThirtyDual.lean](../../LocalPerfectoid/ThirtyDual.lean). Sheafiness follows for a complete strongly noetherian Tate ring by Huber’s theorem.

## 2. Noetherianity across a cut

Let $B,C,D$ be noetherian commutative Banach algebras over a nontrivially valued field $F$. Let $p:B\to D$ and $q:C\to D$ be continuous flat $F$-algebra maps with dense images, such that $(b,c)\mapsto p(b)-q(c)$ is surjective. Then the algebraic pullback $A=B\times_D C$ is noetherian.

Here is a short argument using stability of surjectivity under perturbations. For a tuple $g\in A^m$ write $Z_B,Z_C,Z_D$ for the modules of relations on its images. The module $Z_D$ is a closed subspace of $D^m$ and finite over $D$. By the equational criterion for flatness, every relation in $Z_D$ is a finite linear combination over $D$ of images of relations from $Z_B$. Approximating the coefficients in $p(B)$ proves density of the image of $Z_B$. The same argument applies to $Z_C$.

Choose $D$-generators $w_1,\ldots,w_n$ of $Z_D$. For two tuples $x,y\in Z_D^n$ consider the operator
$$
 L_{x,y}:(B\times C)^n\longrightarrow Z_D,\qquad
 (b,c)\longmapsto\sum_i\big(p(b_i)x_i-q(c_i)y_i\big).
$$
Its dependence on $(x,y)$ is continuous in operator norm. The scalar difference hypothesis implies $L_{w,w}$ is onto. Surjective continuous linear maps between Banach spaces form an open set, so choose $x$ from the image of $Z_B^n$ and $y$ from the image of $Z_C^n$ with $L_{x,y}$ onto. In particular the difference of the two relation modules surjects onto $Z_D$. No continuous linear right inverse is required.

If an element of $A$ belongs to the ideal generated by $g$ on both pieces, the two coefficient vectors differ on the overlap by a relation in $Z_D$. Lift that discrepancy as a difference of relations and subtract those lifts. The resulting coefficient vectors agree over $D$ and hence descend to $A$. Finally every ideal of $A$ has a finite subset generating its extensions on both pieces. Apply the descent just proved to this subset.

This argument is formalised in [ThirtyPatching.lean](../../LocalPerfectoid/ThirtyPatching.lean), culminating in `ScottishThirty.Patching.noetherian_pullback`. The theorem allows a ring with arbitrary maps satisfying the pullback conditions.

## 3. Checking the application

At a rational cut $t$ of the ordinary annulus, take the two side algebras and the singleton overlap **after** quotienting by the fixed element $g$ of nonzero empty component. There are three points to check before invoking the patching theorem.

1. The unquotiented difference map is onto by the coefficient replacements in the [ordinary construction](Problem30Ordinary.md). The uniform constant in that argument is independent of the number of factors in a monomial. In combining the terms of a rational coefficient it matters that a single factor may contain all variables of a given index. This is the purpose of adding replacement variables for whole monomials.
2. The pullback property passes to the quotient. For a pair that agrees modulo $g$, lift the overlap discrepancy divided by $g$ as a difference, and subtract the corresponding multiples of $g$ on both sides. For injectivity, any two local quotients of a global element by $g$ agree on the overlap because multiplication by $g$ there is injective. Indeed $g^2$ acts componentwise by a nonzero Laurent series. The lower bounds at the endpoint Gauss norms also give closedness of the images of multiplication by $g$, so the quotients are Banach.
3. The overlap quotient is noetherian by its description as a quotient of a finite extension of a rational singleton algebra. Flatness from each noetherian side uses the single-variable presentation $C\langle U\rangle/(U-u)$, where $u$ is a unit in the side ring. On series with coefficients in any finite module the coefficient recurrence proves that multiplication by $U-u$ is injective. Exactness of the null-sequence functor follows from strictness of maps of finite modules over a noetherian Banach algebra. This proves flatness by the two-term resolution in §5 of the [longer draft](Problem30.md).

The quotient step in item 2 is formalised in [ThirtyFlat.lean](../../LocalPerfectoid/ThirtyFlat.lean) as `Cut.modulo`. The result `noetherian_of_singletons` combines the patching theorem with Tau Ceti’s Laurent quotient theorem. It takes the indicated one-variable presentation of each restriction as input and deduces flatness.

After these checks the theorem applies successively to a finite subdivision. Away from the thresholds and $b$ the ordinary pieces are finite extensions of rational annulus algebras. At each threshold and at $b$ the single leading Laurent exponent of $g^2$ gives the Weierstrass reduction of §6 of the longer draft. This uses irrationality only at those particular points. None of the induction requires treating the infinitely many free coordinates on the singleton $b$ as a finite extension.

Two further lemmas in the same file justify the global deductions.

* `rational_subdivision` applies to the property that the quotient by the restriction of $g$ is noetherian. A Lebesgue number makes this property local on all sufficiently short pieces. Each longer piece can be cut at a rational point in its middle third, so at each stage all lengths decrease by a factor at most $2/3$.
* `noetherian_of_retract` removes the restriction to quotients by elements with nonzero empty component. Take $R$ to be the subalgebra omitting the free coordinates. Its inclusion into the full graph algebra $A$ has a retraction setting those coordinates to zero. Given $0\ne g\in R$, the quotient $R/(g)$ is an image of $A/(g)$, hence noetherian. To generate any nonzero ideal of $R$, choose one nonzero element in it and lift generators modulo that element. Finally $A$ is finite over $R$ because only finitely many coordinates are free.

The remaining Lean work includes constructing the constrained rings with their endpoint norms, proving the difference and singleton presentation results, and implementing the Weierstrass induction. The concrete example therefore remains a mathematical argument for review.
