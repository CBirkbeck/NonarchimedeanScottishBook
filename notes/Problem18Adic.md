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

## Restriction from the full small étale site

Use the full subcategory of adic spaces over the base satisfying Tau Ceti's analytic étale local description. Equip it with the Grothendieck topology generated by jointly surjective families. Theorem `ScottishEighteen.Affinoid.continuous_inclusion` proves continuity of the inclusion of the finite étale site. Thus `restrictSheaves` is literal restriction of sheaves on this category and works with arbitrary target categories.

The main geometric ingredient is `ambient_square`. Any two maps of finite étale adic covers with common target have a pullback in adic spaces which is itself a finite étale cover of the original base. On pairs use the algebraic tensor product equipped with the finite module topology and integral closure of the plus ring. Its completed pushout property follows from `recover`, its sheafiness from Problem 9. Tau Ceti's universal property gives a pullback in the ambient adic category. This verifies compatibility of families after inclusion, while joint surjectivity gives preservation of covers.

Continuity alone does not imply that arbitrary epimorphisms remain epimorphisms after restriction, nor that a locally constant finite sheaf retains its rank there.

## Étale sheaves split by finite étale covers

Theorem `ScottishEighteen.Affinoid.etale_frame_tower` begins with a sequence $L_n$ of sheaves of abelian groups on the full small étale site. For each $n$, assume that on a nonempty finite étale cover the sheaf $L_n$ is trivial with fibre $(\mathbf Z/p^{n+1})^d$. A trivialization identifies sections over every étale object mapping to the cover with locally constant functions on that object, compatibly with restriction. No compatibility of the different trivializations is assumed. The transition maps need only have local lifts, meaning that every section on a nonempty étale object lifts after passage to some nonempty étale object over it. A jointly surjective lifting family suffices.

The conclusion gives finite étale surjective adic stages and transitions, representation of the frame functor on finite étale test objects, and the trace test for the completion.

1. Transitive finite étale covers have connected underlying adic spaces. Indeed, the inclusion of a clopen subspace is finite étale, as can be checked over the complementary open cover. Compositions over the base remain finite étale by the global pair presentations. Thus a nonempty clopen subspace gives a nonempty invariant image in the geometric fibre, hence the entire fibre and by the comparison of covering families the entire adic space.
2. For any trivialization on a pointed finite étale cover, taking germs of constant sections identifies the given abelian group with the stalk on the finite étale site. For surjectivity lift a representative and the chosen point simultaneously to a transitive cover, where every locally constant function is constant. For injectivity use nonemptiness of any pointed cover.
3. Given two trivializations, choose a common pointed transitive refinement. On this refinement the transition is surjective on sections. A local lift of a section becomes constant on a nonempty open of its domain. That constant extends to the entire refinement. Both the image of this extension and the original target section are constant in the target trivialization, so equality on a nonempty open over the refinement implies equality everywhere. The resulting stalk surjection proves that the restricted sheaf map is an epimorphism.

The argument below constructs finite étale trivializations from arbitrary étale trivializations at each finite level when the base has connected spectrum.

## Refining arbitrary étale neighbourhoods

Theorem `ScottishEighteen.Patch.Chart.dominance` works for a complete Hausdorff stably uniform Tate pair, without connectedness or any restriction to rank-one points. Given an étale map $Y\to X$ in Tau Ceti’s local description and $y\in Y$, it provides a rational neighbourhood $U$ of its image, a finite étale surjection $P\to U$, and an ordinary open cover of $P$ with maps to $Y$ over $X$. Applied to the members of any jointly surjective étale trivializing family, this gives a rational cover of the base with finite étale surjections on which the local system is trivial on ordinary open covers.

1. `etale_refinement` shrinks the target in an arbitrary étale factorization to a stably uniform rational neighbourhood, using the complete-pair base change in `Model.refine`. The new finite étale space $D$ has an ordinary open containing a lift of the point and mapping to $Y$ over $X$.
2. `orbit_refinement` uses a finite étale torsor splitting the finite étale algebra of $D$. This works even when the rank varies. A valuation on $D$ lifts to a valuation on a factor of the split algebra by faithful flatness. That factor is cut out in the torsor by an idempotent. A rational neighbourhood on which the idempotent is a unit gives a map to $D$ through the original point.
3. The locus in the torsor where the map to $X$ factors locally through $Y$ is open. Every point over the same base point lies in this locus, by transitivity on adic fibres. Finite étale openness and another rational restriction give the claimed result. The argument does not isolate one point of a higher-rank fibre in a clopen piece.

The following descent argument constructs the representing finite étale pair.

## Effective finite étale descent on affinoid opens

For a stably uniform affinoid open $U$ of $X$, let $F$ be the restriction of an étale sheaf on $X$ to the finite étale algebras over $R=\mathcal O(U)$. Assume there is a finite faithfully flat étale $R$-algebra $S$ over which this restriction is represented by a finite étale $S$-algebra $B$. Theorem `ScottishEighteen.Affinoid.effective_on_open` shows the restriction is represented by a finite étale $R$-algebra. No connectedness hypothesis on $U$ is needed.

For the algebraic theorem `ScottishEighteen.Effective.effective`, the universal section $x\in F(B)$ defines a map $\theta:B\to S\otimes_R B$ of $S$-algebras by requiring its image under $\theta$ to be the restriction of $x$ along the right inclusion. The counit and coassociativity identities follow by uniqueness. Tau Ceti's effective descent theorem for algebras produces the subalgebra $D$ where $\theta(b)=1\otimes b$, with $S\otimes_R D\simeq B$. Finiteness and étaleness descend. Any two maps out of $B$ agreeing on $D$ give the same image of $x$, by evaluating the two factors of $S\otimes_R B$ along the two maps. Thus $x$ descends to a section $z\in F(D)$. For any $y\in F(A)$ the corresponding $S$-map $B\to S\otimes_R A$ respects the coactions, again by uniqueness. This gives a map $D\to A$ taking $z$ to $y$, unique after faithfully flat base change.

The analytic input `descent_algebras` verifies the sheaf equalizer for the actual finite étale affinoid tests. An injective map of finite étale algebras induces a surjection of adic spaces by integral lying over and the support comparison. Compatibility on finite étale tests suffices for the full sheaf equalizer because their pullbacks are also pullbacks in the category of adic spaces.

## Ordinary gluing and local models for arbitrary finite local systems

Theorem `ScottishEighteen.Affinoid.Site.local_model` begins with a sheaf of abelian groups on the full small analytic étale site, trivial with finite fibre $M$ on a jointly surjective family of arbitrary étale objects. At each point it produces a rational base neighbourhood and a finite étale surjection over that neighbourhood on which the sheaf is represented by a finite étale pair. Universality is tested on every small étale object mapping to this surjection. No compatibility between the initial trivializations is required.

* `Chart.discrete` constructs the constant finite cover by taking the product algebra. Its sheets are rational by the idempotents. Maps into it are precisely locally constant labels, by gluing on the open fibres of the label.
* `Site.ordinary` gives finite étale representability for a sheaf trivial on ordinary opens of a stably uniform affinoid étale over the base. It applies the Laurent tree to the property of having a representing model. On the overlap of a binary cut each universal section determines a unique comparison map to the other model, and uniqueness gives inverse comparisons. The pair gluing theorem constructs a finite étale pair over the parent. The two universal sections glue by the sheaf axiom, and the universal property follows locally on arbitrary test objects by gluing adic morphisms on ordinary opens.
* Apply the geometric refinement `Chart.dominance` to the initial trivializations. The finite étale surjection is stably uniform by Problem 9. The ordinary cover upstairs lies in the scope of `Site.ordinary`.

The modules `TestModel`, `RepresentLocal` and `LocalAbove` then descend this model from the finite étale surjection $B\to A$ to its rational base. For a small étale sheaf $P$ of sets the finite étale algebras over $A$ form a subcategory of test objects. The representing pair over $B$ is finite étale over $A$ by composition, so it can be replaced, together with $B$, by the corresponding standard algebra objects using the equivalence of finite étale covers. On these objects the universal section satisfies the algebraic representability property `Effective.Represents`. The surjection induces a faithfully flat ring map. Application of `Effective.effective` produces a finite étale pair $D$ over $A$, a section $z$ on $D$, an isomorphism of the original model with $B\otimes_A D$ and compatibility of $z$ with the original section. The algebraic tensor in this square is a completed pushout and hence gives a pullback in the whole category of adic spaces. By the universal property of this pullback one gets `Site.local_above`. For every étale test $Z$ equipped with a map to $B$, evaluation at $z$ identifies maps of $Z$ to $D$ over $A$ with sections of $P$ on $Z$. The map of $Z$ to $B$ need not be finite or affinoid. The remaining descent at this point concerns arbitrary tests over $A$.

## Descent on arbitrary small étale tests

`Site.finite_representation` gives a finite étale model over the whole affinoid, and `Site.represented` gives the universal section on it. This statement needs neither connectedness nor a geometric point of the base. It applies to the underlying set functor of an abelian sheaf with `FiniteLocal`.

* `RefineTest` constructs an open neighbourhood of each point of a test object over a specified open $A$, of the form $D$ open in $F$ finite étale over a rational domain $V$ contained in $A$. Both $F$ and $D$ are stably uniform affinoids. In `Good` this kind of test chart is shown to be stable under pullback of any finite étale map $B$ to $A$. Indeed one can first pull back to $F$ and then restrict to the open $D$. Thus both $D'$ obtained by this base change and its double overlap over $D$ are objects of the small étale site.
* `PullFull` checks that the resulting fibre products have the algebraic tensor lifting property, as well as the universal property in the category of adic spaces. Surjectivity is preserved by faithful flatness. `DescendMap` descends morphisms into the finite étale target along this affinoid cover by the faithfully flat equalizer on rings. The descended map automatically respects the topology and integral elements by the finite étale pair property.
* `OnTests` and `LiftTest` apply this to a section on $D$. The representing map over $D'$ agrees on the double overlap by uniqueness there. Descent gives the required map, and the separatedness axiom of the sheaf identifies its section. For an arbitrary small étale test, uniqueness on the open affinoid charts implies uniqueness on every overlap. One therefore glues the maps using ordinary open gluing. This proves representability over $A$ on the entire small étale site.
* `BaseModel` uses finite étale base change to pass to each rational subdomain, and the Laurent tree gluing theorem produces the global representing model.

## Splitting and the frame tower

For connected $\operatorname{Spec} R$ and a chosen geometric point, `Site.split` proves `SplitByFinite` for any `FiniteLocal` sheaf. This supplies the earlier missing hypothesis of `Affinoid.etale_frame_tower`. Consequently `Affinoid.local_frame_tower` in `LocalSystem` uses only separately locally constant finite levels, of type $(\mathbf Z/p^{n+1})^d$, and transitions with `HasLocalLifts`. It constructs the finite étale frame tower and the equivalence with the trace test when $p$ is invertible or zero. The frame functor in this theorem is evaluated on finite étale objects.

* `ConnectedSplit` splits a finite étale algebra over a finite étale torsor and then chooses a connected refinement by taking a Galois object over a point of its geometric fibre. The refinement has connected spectrum. Its adic space is connected by the comparison of jointly surjective families with geometric fibres. As a result, total splitting by idempotent factors becomes a literal finite product of the base algebra. The cover is surjective on all adic points.
* `SheetsPull` realizes the split tensor product as a completed pushout of pairs, hence a pullback of adic spaces. `Labels` uses this square to identify the underlying set sheaf with locally constant labels on all small étale objects over the cover.
* `AdditiveLabels` identifies the label set with the group of global sections on the connected cover. The identification respects addition on every test since one can shrink at a point until both summands have constant labels. Evaluating two additive trivializations at a common point identifies the fibre groups. `Splits` finds such a common test by pulling the finite étale surjection back to an affinoid open of an original trivializing object.
