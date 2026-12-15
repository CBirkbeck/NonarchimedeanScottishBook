# Problem 18. From adic monodromy to the trace criterion

Let $S=(A,A^+)$ be a complete Hausdorff stably uniform Tate pair, with any ring of integral elements $A^+$. Write $X=\operatorname{Spa}(S)$. Consider the full subcategory $\mathcal C_S$ of adic spaces over $X$ consisting, up to isomorphism over $X$, of spectra of finite étale Huber pairs over $S$. The condition here is global on $X$. For a finite étale $A$-algebra $B$, use the finite module topology and the integral closure $B^+$ of the image of $A^+$ in $B$.

In [Adic.lean](../LocalPerfectoid/Questions/Q18/Adic.lean), `ScottishEighteen.Affinoid.equivalence` identifies $\mathcal C_S$ with the opposite category of finite étale $A$-algebras. Stable uniformity ascends by Problem 9, so the spectra are sheafy. Huber's bijection for complete Hausdorff sheafy pairs and the universal property of the finite module topology give full faithfulness. The theorem `includes` works with the topology and plus ring of any given finite étale pair. The theorem `etale_cover` shows that every object has a finite étale structure morphism in Tau Ceti's category of adic spaces.

Suppose $\operatorname{Spec} A$ is connected and choose a geometric point $x$ of it. Transport its fibre functor to $F_x$ on $\mathcal C_S$. The theorem `monodromy` identifies the two automorphism groups as topological groups. The equivalence `classification` identifies $\mathcal C_S$ with finite continuous $G$-sets for $G=\operatorname{Aut}(F_x)$, and `classification_action` verifies that $g$ acts by its component on each fibre.

For any prime $p$, rank $d$ and entrywise continuous representation $\rho:G\to\mathrm{GL}_d(\mathbf Z_p)$, the construction gives a tower $X_n=\operatorname{Spa}(A_n,A_n^+)$ over $X$. Its fibre at level $n\geq 0$ is $\mathrm{GL}_d(\mathbf Z/p^{n+1})$ with left multiplication by the reduction of $\rho$. The fibre maps are the reduction maps by `frame` and `frame_natural`. The finite stages and all transitions are finite étale surjections. No transitivity of monodromy is required.

The maps on rings are topological embeddings, using faithfully flat finite projective splittings. In [Analytic.lean](../LocalPerfectoid/Questions/Q18/Analytic.lean), the colimit $L$ has neighbourhood basis $\varpi^m\bigcup_i A_i^\circ$ at zero for a pseudo-uniformizer $\varpi$ from the base. This topology restricts to the original one at each stage. The separated completion $B$ contains the stages as closed subrings with dense union. With $B^+$ the closure of the image of $\bigcup_i A_i^+$, `Frames.comparison` in [Plus.lean](../LocalPerfectoid/Questions/Q18/Plus.lean) gives a homeomorphism
$$
|\operatorname{Spa}(B,B^+)|\simeq\varprojlim_i |X_i|
$$
and descends every rational open to a finite stage.

If $p$ is a unit or zero in $A$, `Affinoid.perfectoid_iff` says that $B$ is perfectoid at $p$ exactly when there are $n$ and a topologically nilpotent unit $\pi\in A_n$ with $p\in\pi^{2p+2}A_n^\circ$ such that for every $i\ge n$ and $a\in A_i^\circ$, some $j\ge i$ admits an element integral over $A_j^\circ$ of trace $\pi$ in
$$
A_j[Z]/(Z^p-\pi^{2p}Z-a).
$$
Here $\pi,a$ denote the images at level $j$. The ring theorem `Frames.perfectoid_iff` also works over a complete Hausdorff uniform Tate base given monodromy on the algebraic finite étale category.

The comparison with arbitrary sheaf-theoretic local systems on the adic étale site remains open in this formalisation. In particular, Tau Ceti's general finite étale condition is local on the target. Global presentation of every such map by a finite étale Huber pair over $S$ would need a further argument. The inverse limit assertion above concerns spectra and rational opens.
