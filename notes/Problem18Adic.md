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

[Global presentation](Problem18Patching.md) identifies this category with all finite étale adic morphisms to the base in the target-local definition. The comparison with arbitrary sheaf-theoretic local systems on the adic étale site remains open in this formalisation. The inverse limit assertion above concerns spectra and rational opens.

## Recovering integral monodromy from finite fibres

Theorems `ScottishEighteen.Frames.compatible_bases` and `reconstruct` begin with finite abelian groups $M_n$ individually isomorphic to $(\mathbf Z/p^{n+1})^d$, surjective additive transition maps and compatible actions by additive automorphisms of a topological group $G$. Assume the orbit maps to the finite fibres are locally constant. Then compatible bases exist, and a continuous representation $G\to\mathrm{GL}_d(\mathbf Z_p)$ induces the given actions and transitions in these bases.

Indeed, in arbitrary bases a surjective additive transition has the form $v\mapsto A\bar v$. Its columns are the images of the standard generators. The matrix $A$ is surjective on the smaller free module and therefore invertible by finiteness. Lift $A^{-1}$ to an invertible matrix one level higher and change the basis there. Recursion yields compatible bases. The finite action matrices are now compatible entrywise. Taking $p$-adic limits of their entries gives matrices respecting multiplication, identity and hence inverses. Continuity follows by imposing a single finite congruence at a time.

## From sheaves on the finite étale site to the analytic frame tower

Suppose $S=(A,A^+)$ is a complete Hausdorff stably uniform Tate pair with $\operatorname{Spec} A$ connected. Choose a geometric point $x$ of the latter. Use the full category of finite étale maps of adic spaces to $\operatorname{Spa}(S)$, as identified by `covers_iff`. Its finite étale topology is defined by joint surjectivity on the geometric fibre $F$ at $x$.

Take any sequence $L_n$ of sheaves of abelian groups on this site, with epimorphisms $L_{n+1}\to L_n$. The assumption on the fibres is just that at $F$ the $n$th stalk is isomorphic as an abelian group to $(\mathbf Z/p^{n+1})^d$. There is no input of a representation, compatible bases, finite étale trivializations or representability.

* The site point attached to $F$ has stalk functor the filtered colimit over pointed neighbourhoods. Every automorphism of $F$ acts additively on the stalk by moving the point of a germ. Orbit maps to discrete stalks are locally constant since a germ has a representative on one finite object. The stalk functor sends epimorphisms of sheaves to surjections. The integral reconstruction result thus gives continuous monodromy and compatible coordinates.
* A section over a finite cover $U$ is exactly an equivariant assignment of stalk elements to the points of $F(U)$. Equality of all germs gives equality over a covering family, proving uniqueness. For existence, lift each designated germ over a pointed cover, then lift that point together with the specified one on $U$ to a single transitive cover by the Galois category result. Equivariance gives all required germs there. Uniqueness makes these sections compatible, so they glue.
* Frames on $U$ are tuples of $d$ sections giving bases on all of $F(U)$. Equivalently they are equivariant assignments of invertible matrices to the finite fibre. The Galois equivalence now gives natural bijections between frames and maps over the base to the finite étale adic stages. The projections act on sections by the given transition maps.

The main statement is `ScottishEighteen.Affinoid.frame_tower`. When $p$ is invertible or zero in $A$, it gives those natural bijections, compatibility with reduction, finite étale surjectivity of all maps, and the equivalence of perfectoidness of the separated completion with the finite trace test.

This directly treats sheaves on the finite étale site. Passage from the full small étale site would require showing that each locally constant finite sheaf there is recovered from its restriction to finite étale maps. The proof uses the geometric fibre convention for the finite étale topology.

The theorem `ScottishEighteen.Affinoid.adic_cover_iff` proves that the geometric fibre condition on any family of arrows of the finite étale site is precisely joint surjectivity on the underlying adic spaces. Indeed, the image on adic spectra of each finite étale pair map is the inverse image under the support map of its image on prime spectra. Every maximal ideal is the support of an adic point, and images on prime spectra are stable under generalization by flatness. This gives equivalence of joint surjectivity on the adic and prime spectra. The finite étale Galois category theorem comparing the scheme and geometric fibre conditions completes the proof.
