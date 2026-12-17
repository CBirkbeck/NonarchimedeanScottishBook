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

[Global presentation](Problem18Patching.md) identifies this category with all finite étale adic morphisms to the base in the target-local definition. The inverse limit assertion above concerns spectra and rational opens. For the construction from sheaves on the small analytic étale site over a complete Hausdorff stably uniform Tate pair, see [the frame functor](#frame-functor-on-the-entire-small-étale-site) and [the vector functor](#the-literal-space-of-vectors).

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

## Frame functor on the entire small étale site

The stronger theorem `Affinoid.full_frame_tower` in `FullSystem` represents the frames on *all* small étale test objects. This is important because the Galois equivalence first classifies sections on finite étale covers. The assertion about completed rings and the trace test remains unchanged.

The predicate `Site.FrameTest` requires a tuple to be a basis whenever, after pullback to a nonempty trivializing test, it has constant coordinates. The clopen fibres of its finitely many coordinates give the equivalent pointwise test, including for disconnected tests. `FullFrame` gives a sheaf of these tuples. For the local check of the basis condition, a bad constant tuple would give two distinct constant sections on a nonempty trivializing object agreeing on every element of a covering sieve. The sheaf axiom excludes this.

* `FramePoint` and `FrameCross` turn a frame over a finite étale object into a full frame. Over a trivializing finite cover, any tuple on a finite étale object becomes constant on suitable clopen subsets. These subsets are again finite étale and every nonempty one admits a point above the chosen geometric point. The finite-site germ test then implies the pointwise basis condition. Comparing trivializations on a common refinement handles arbitrary test objects.
* `AboveFrame` proves representability on every test mapping into the chosen finite splitting cover. Uniqueness is inherited from finite tests by cutting out the clopen locus on a finite étale fibre product where the pulled-back tuples agree. Existence follows by gluing the finite representing maps of the constant labels on ordinary opens.
* `FrameRepresent` applies the descent on arbitrary tests proved in `LiftTest` to this frame sheaf. `FullSystem` identifies transition maps by pulling back the equality for the universal tuples. Thus frames of the sheaf on the full site are compatible with the previously constructed finite étale surjections at every level.

`LocalLifts` supplies `Site.frame_iff`, the pointwise basis criterion for `FullFrame`, and `Site.hasLocalLifts`. The latter deduces the lifting hypothesis from Mathlib’s `Sheaf.IsLocallySurjective` without assuming existence of small-valued sheafification on a large site. The zero section lifts immediately. For a nonzero section the covering sieve of arrows admitting lifts must include a nonempty test by separatedness.

## Arbitrary bases and the choice of modulus

Theorem `ScottishEighteen.Affinoid.arbitrary_frame_tower` constructs the full frame tower and proves the trace criterion for an arbitrary complete Hausdorff stably uniform Tate pair. The prime may be a nonzero zero divisor. No connectedness, base point, field or global trivializing cover is required.

The inputs are sheaves of abelian groups $L_n$ on the small analytic étale site locally isomorphic to the constant sheaves with fibre $(\mathbf Z/p^{n+1})^d$ for one fixed finite rank $d$, together with maps $L_{n+1}\to L_n$ having local lifts. The lifting hypothesis is weak. Any section on a nonempty object need only lift over one nonempty test mapping to that object. Jointly surjective lifting families suffice. The outputs are finite étale $R$-algebras $B_n$ and finite étale surjective transition maps on their adic spaces, with natural equivalences between maps into the levels and frame tuples on **every** test object. The transition is componentwise application of $L_{n+1}\to L_n$. The completed direct limit uses the union of the power-bounded subrings with the topology defined by a pseudouniformizer from $R$. For any such choice, it is perfectoid at $p$ exactly when `TraceCriterion p` holds for the finite rings and transition maps. Theorem `Successive.comparison` identifies its adic spectrum, for the completed union of the finite plus rings, with the inverse limit and descends every rational open.

Here is the argument for disconnected bases.

1. `FiniteSets.lean` extends the descent argument to locally constant finite sets. On a trivializing test, the universal label is represented by a disjoint union of copies. The existing descent first glues over ordinary opens, descends across the finite étale surjections in the dominance lemma and finally glues over rational opens.
2. `FrameLabels.lean` trivializes the frame sheaf above any trivializing test for $L_n$. Its labels are bases of the standard fibre. A tuple with pointwise basis labels is a frame since evaluation of the change of coordinates between two trivializations at a point is an additive isomorphism. This uses the finite tuple to make the labels simultaneously locally constant. The set-valued result gives finite étale representability of the entire frame sheaf.
3. `TestLifts.lean` obtains trivializing tests through every point of any small étale object by pulling back a finite étale surjection from the dominance lemma over a test chart and restricting to ordinary opens. Given simultaneous trivializations of consecutive levels, the induced map on fibres is surjective at each point. Indeed, restrict to an open over which all images of the finitely many constants are constant. A lift on any nonempty further test then supplies the desired fibre value.
4. `FrameLifts.lean` identifies these surjections with reduction followed by an automorphism. They carry bases to bases, and every basis lifts by surjectivity of reduction on general linear groups. After lifting at a point, restrict to an open where the target tuple equals the image of the lifted tuple. Thus the reduction of frame sheaves lifts over every point.
5. `FrameSteps.lean` transports each representing pair to a finite étale algebra with its natural module topology and integral closure of the given plus ring. Representability realizes reduction as an actual surjective morphism. `Successive.lean` and `SuccessiveLimit.lean` form all composites, obtain faithful flatness and topological embeddings, and apply the analytic completion and spectrum comparisons.

For the trace test, `TraceModulus.lean` avoids dividing by $p$. Suppose $A$ is reduced, $R\subset A$ is integrally closed in $A$, and $p=de$ with $d$ a unit in $A$ and $e\in R$. For an integral element $x$ of a finite free algebra, the trace difference $a=\operatorname{Tr}(x)^p-\operatorname{Tr}(x^p)$ is $p$ times an integral element in the product of algebraic closures of all residue fields. Hence $a/d$ maps there to an integral element. Injectivity and integral closedness imply $a/d\in R$. Now use $d=\pi^{2p}$, a unit in $A$, and $e=p/\pi^{2p}\in R$ by the smallness condition. The trace argument requires only this congruence modulo $\pi^{2p}$. The other direction already worked without a restriction on $p$. Theorems `perfectoid_iff_traces_any` and `perfectoid_iff_traceCriterion_any` give both the subring and intrinsic tower formulations, the latter in `TowerModulus.lean`.

These results concern full frames of finite free levels of fixed rank and the spectral completed union in the stated tower convention. No single monodromy representation or decomposition into connected components is used for the arbitrary-base result.

## Which transition condition is needed?

`ScottishEighteen.Affinoid.reduction_frame_tower` takes the local presentation of a finite free $\mathbf Z_p$-system as its sole sheaf hypothesis. On a jointly surjective étale family, separately for each $n$, the adjacent levels are constant free sheaves of rank $d$ over $\mathbf Z/p^{n+2}$ and $\mathbf Z/p^{n+1}$, and the transition in those coordinates on every further test is coefficient reduction. No global compatible atlas is assumed.

Theorem `reductions_iff` proves precisely that this is equivalent to separate local freeness at each level together with **epimorphic transitions in the category of abelian sheaves on the full small analytic étale site**. Given separate local freeness, `lifts_iff_epi` and `Site.lifts_iff_locallySurjective` identify the old hypothesis `HasLocalLifts` with both epimorphicity and Mathlib’s `Sheaf.IsLocallySurjective`. The maps must be specified as part of the system. Separate levelwise local freeness alone would allow zero transition maps even between constant systems.

To see why weak lifting suffices, take simultaneous trivializations through a given point and shrink so the images of the finitely many source constants are constant. Lifting to just one nonempty test then proves surjectivity of the map on those labels. Every such surjection is coefficient reduction followed by an automorphism of the target. Changing coordinates gives the reduction atlas. Conversely coefficient reduction admits lifts on every test over each chart, by composing the locally constant coordinates with a set-theoretic section. Pullback stability of covering sieves gives local surjectivity.

The categorical epimorphism statement needs some care for the universes in Lean. The site of analytic tests is larger than the value types of the abelian sheaves. For **any** morphism of locally constant finite abelian sheaves, `BigQuotient.lean` first sheafifies the presheaf of section quotients in a larger universe. On any test where the morphism is a constant homomorphism of the label groups, choose a representative of each target coset. This pointwise normalization is natural on further tests and fixes the image in the quotient. Two sections with the same quotient section have locally equal normalizations and hence equal normalizations. Thus the normalized representatives of any quotient section glue, and the map on sections is surjective on this chart. This is `Normalizer.lean`. On an arbitrary test, choose one such chart through each point. The sheaf property embeds the sections of the large quotient into a small product of small sets, so the sheaf descends to the original universe. Epimorphicity now kills the quotient map, hence every section locally lifts. This is `SmallQuotient.lean` and `finite_epi_iff` in `TransitionTest.lean`.

The equivalent quotient formulation is `ScottishEighteen.Affinoid.Site.reductions_iff_quotients`. In addition to separate finite free levels it asks only that $L_{n+1}\to L_n$ exhibit the latter as the **sheaf** cokernel of multiplication by $p^{n+1}$ on the former. Thus `Site.quotient_frame_tower` applies directly to inverse systems in the sheaf quotient convention. The cokernel universal property follows by gluing the values on local preimages. Any morphism annihilating $p^{n+1}$ is constant on such preimages, since their difference is locally a multiple of $p^{n+1}$ by coefficient reduction on a simultaneous trivialization. This does not require quotient formation to commute with sections over every test.

## Different ranks on different components

`ScottishEighteen.Affinoid.variable_frame_tower` in `Varying.lean` removes even a global rank choice. `Site.VariableReduction` asks for an étale cover separately for each transition with some finite rank on each member and ordinary coefficient reduction in those coordinates. No bound on these local ranks, no component decomposition, and no choice of point is supplied.

The presheaf `RankFrame` uses a sequence of sections. On any rank d test the first d entries must be a basis and every following entry must vanish. This is a sheaf by descent of the sections, the local frame condition, and vanishing. Two trivializations through any point have equal rank by cardinality. Hence on a rank d chart these sequences are exactly the usual d-tuples of frames via `rankEquiv`. In particular the indexing convention introduces no additional labels or automorphisms. The frame sheaf is represented by a finite étale pair by analytic descent allowing a different finite set on each member. The transitions are finite étale surjections on adic spaces by lifting a basis locally, with both tails zero. The same completed tower criterion and comparison apply.

## Variable rank in the quotient convention

`ScottishEighteen.Affinoid.cofinal_quotient_frame_tower` uses exactly two sheaf hypotheses. Each transition is the sheaf cokernel of multiplication by the lower modulus. Through each point there are trivializations of arbitrarily high levels of the system by finite free modules over their coefficient rings. For ordinary systems the second hypothesis follows by taking the requested level itself. The cofinal sets of levels, the charts and the ranks can depend on the point. No simultaneous trivializations are assumed.

The key preliminary lemma `Site.Quot.cokernel_surjective` proves local surjectivity of any sheaf cokernel in this small-valued category, with no local finiteness assumed on either object. Sheafifying the section quotient gives a larger universe of coefficients. The **kernel of the quotient map** embeds sectionwise into the enlarged target, so this kernel descends to the small category. The given normal epimorphism factors through that small subobject, which must then be the whole target. The quotient map vanishes, proving local surjectivity.

Write the transition as f from L to K, with modulus m = p^(n+1). The next transition ensures pm kills L. Thus multiplication by p on L factors through f by its cokernel universal property. In particular ker(f) is killed by p. In any free trivialization of L the p-torsion consists of multiples of m, hence the actual kernel on sections coincides with the kernel of ordinary coefficient reduction. This holds on every further test. To see that f is surjective on sections of the trivializing chart, take local lifts, reduce their coordinates and lift the reduced coordinates by a fixed set-theoretic section. The normalized lifts agree on overlaps and therefore glue. This identifies sections of K over the whole chart with the expected locally constant functions. It gives compatible trivializations on that chart and realizes f as the standard reduction. Descending finitely many levels from a cofinal trivialization completes the argument. Theorem `variable_reduction_of_quotient` supplies the sole hypothesis of `variable_frame_tower`.

## Representing compatible frames on the entire analytic étale site

For a complete Hausdorff stably uniform Tate pair $S$ and prime $p$, use the full frames of the finite levels of the local system. The ranks may vary locally. The input to [completed_frames](../LocalPerfectoid/Questions/Q18/CompletedFrames.lean) consists of the coefficient sheaves, their reduction maps with the sheaf cokernel condition, and finite free trivializations at cofinally many levels through each point. The finite-level theorem already constructs a tower $X_i$ of finite étale covers and the completed pair $T$. Write $X=\operatorname{Spa}(S)$ and $Y=\operatorname{Spa}(T)$.

For every object $U$ of the small analytic étale site, let $\mathcal F(U)$ be the set of sequences of frames on $U$ compatible under coefficient reduction. Let $\mathcal C(U)$ be the set of compatible maps $U\to X_i$ over $X$. The sheaf $\mathcal F$ is obtained by gluing each frame separately and using separatedness to descend the equations. Naturality and transition compatibility of the finite-level equivalences give an [isomorphism of sheaves](../LocalPerfectoid/Questions/Q18/FrameFunctor.lean) $\mathcal C\simeq\mathcal F$. Induction on the upper index shows that the equations for successive arrows imply those for every transition.

Whenever $T$ is sheafy, the canonical projections induce a natural bijection
$$
\operatorname{Hom}_X(U,Y)\ \simeq\ \mathcal C(U).
$$
In particular the trace criterion supplies such a target, with a perfectoid coordinate ring. The representing adic space need not itself be an object of the small site.

### The completed pair

A compatible system of maps from the finite pairs to a complete Hausdorff uniform Huber pair $D$ extends uniquely to $T$. On the algebraic direct limit the maps send the union of the power-bounded lattices into $D^\circ$. Uniformity of $D$ gives a common bound. The image of a pseudo-uniformizer at the initial level is topologically nilpotent, so its powers carry the common bound into any prescribed neighbourhood of zero. This proves continuity for the actual direct-limit topology. Elements of the plus ring of the algebraic union come from finite plus rings. Tau Ceti's [completion property for pairs](../LocalPerfectoid/Questions/Q18/PairLift.lean) now applies. The [relative equivalence](../LocalPerfectoid/Questions/Q18/TotalEquiv.lean) imposes the triangle over $S$ by testing at the zeroth stage. None of these assertions requires sheafiness of $T$.

### Global adic morphisms

Assume $T$ is sheafy. On a complete uniform sheafy affinoid test, Huber's bijection translates the result for pairs into the [adic lifting property](../LocalPerfectoid/Questions/Q18/ConeAdic.lean). Two maps from **any sheafy pre-adic space** into $Y$ which agree after every projection agree globally. Indeed, composition on global sections restricts the two continuous homomorphisms from the coordinate ring of $Y$ to the same map at each finite level. The union of the finite levels is dense. The global-sections injectivity theorem for maps to an affinoid gives [uniqueness](../LocalPerfectoid/Questions/Q18/ConeExt.lean). Consequently local lifts agree on overlaps and glue.

The [étale test argument](../LocalPerfectoid/Questions/Q18/EtaleLift.lean) uses the local description of an étale morphism, rational refinement on the base and finite étale ascent of stable uniformity. These give open charts by stably uniform affinoids through every point of $U$. Gluing gives the desired lift on $U$. The triangle over $X$ follows from the zeroth projection. Each finite component is composition with the canonical projection, giving [naturality for all arrows](../LocalPerfectoid/Questions/Q18/AdicAll.lean).

The [same gluing argument](../LocalPerfectoid/Questions/Q18/Universal.lean) applies to **every perfectoid test space** $Z$ using its perfectoid affinoid charts. In this case maps $Z\to Y$ correspond to compatible maps $Z\to X_i$ with no étale assumption on $Z$. This latter assertion uses cones of adic morphisms, so it does not evaluate a small-site sheaf on an object outside its site.

All these results use the tower of full frames. No choice of a connected component or of a geometric base point enters the construction.

## Connected monodromy covers and full frames

Suppose $\operatorname{Spec} A$ is connected and choose a geometric point. For a locally constant system with finite free levels of rank $d$ over $\mathbf Z/p^{n+1}$ on the small analytic étale site, assume the map from level $n+1$ to level $n$ exhibits the cokernel of multiplication by $p^{n+1}$. The [monodromy theorem](../LocalPerfectoid/Questions/Q18/Monodromy.lean) constructs a continuous representation $\rho$ with compatible equivariant bases of the fibres, together with the natural frame equivalences on every étale test. Its spectral completion on the connected kernel covers is perfectoid if and only if the full frame completion is perfectoid. Both are tested by the trace condition on the full frame algebras. The proof works for every prime, including when its image is a nonzero nonunit.

### The component of the identity frame

Let $\rho:G\to\mathrm{GL}_d(\mathbf Z_p)$ be continuous entry by entry.
Write $X_n=\mathrm{GL}_d(\mathbf Z/p^{n+1})$ and $H_n$ for the image
of $G$ in $X_n$. The full frame system carries left multiplication by
$G$ through $H_n$. Its distinguished orbit $H_n$ is finite and continuous.
Reduction $H_j\to H_i$ is surjective for $i\le j$ because both images
are taken from the same group. The orbit is transitive. Each stabilizer
is the level kernel, and right multiplication by $H_n$ gives equivariant
automorphisms transitive on the fibre. Thus for a topological group these
are connected Galois objects in the category of finite continuous actions.

The inclusion $H_n\hookrightarrow X_n$ admits an equivariant retraction
compatible with **all** reductions. The choices are set-theoretic. First
a choice of representatives for the right cosets $H_n x$ gives a
left-equivariant map $b:X_n\to H_n$. Multiplication on the right by
$b(1)^{-1}$ normalizes it to fix $H_n$. Use this for level zero.
Suppose $r_n$ has been chosen. Write $f:X_{n+1}\to X_n$ and
$u:H_{n+1}\to H_n$ for reduction, and choose a section $a$ of $u$
carrying $1$ to $1$. Take a normalized retraction $b$ at level $n+1$
and define
$$
 \delta(x)=u(b(x))^{-1}r_n(f(x)),\qquad
 r_{n+1}(x)=b(x)a(\delta(x)).
$$
The discrepancy $\delta$ is constant on each right coset and is $1$ on
$H_{n+1}$. Hence $r_{n+1}$ is equivariant, fixes $H_{n+1}$ and reduces
to $r_n$. Induction gives compatibility for every pair of levels.
The section $a$ need not preserve multiplication. This argument also
works for trivial monodromy and rank zero, with no index bound.

The inverse Galois equivalence realizes the maps of finite sets contravariantly on [finite étale algebras](../LocalPerfectoid/Questions/Q18/OrbitAlgebra.lean). Each kernel cover is [connected and surjective on adic spectra](../LocalPerfectoid/Questions/Q18/OrbitSpace.lean). On the geometric fibre the stabilizer at every point is exactly the kernel of the level representation. Right translations lift to automorphisms by full faithfulness, so the corresponding finite étale schemes are [Galois objects](../LocalPerfectoid/Questions/Q18/OrbitGalois.lean). The retractions and inclusions give compatible algebra homomorphisms in both directions. We use the following more general ascent result.

### Ascent along a map of towers

Let $R$ be a complete Hausdorff stably uniform Tate ring. For a sequence of finite étale $R$-algebras with surjective transitions on adic spectra write $D$ for its spectral completed union. If the structural map $R\to D$ factors continuously through a complete Hausdorff perfectoid Tate ring $P$, then $D$ is perfectoid.

For each level $C$ the map into $D$ factors through $P\otimes_R C$. This is a finite étale algebra over $P$ with its finite module topology and hence perfectoid by the finite étale theorem of Problem 20. The [factorization lemma](../LocalPerfectoid/Questions/Q18/EtaleFactor.lean) verifies completeness, separation and continuity. Thus the union of images of perfectoid algebras in $D$ is dense.

To see why [density suffices](../LocalPerfectoid/Questions/Q18/DenseImages.lean), choose from one of the images a pseudo-uniformizer $w$ with $w^p\mid p$ in $D^\circ$. For each $x\in D^\circ$, take $y\equiv x\pmod{w^pD^\circ}$ from some image. Although $y$ is bounded, its preimage in the perfectoid algebra need not be. The [bounded fraction lemma](../LocalPerfectoid/Questions/Q25/DenseFractions.lean) with denominator one imposes this bound by rational localization and gives $z\in D^\circ$ with $y-z^p\in pD^\circ$. Thus $x-z^p\in w^pD^\circ$, as required.

A [compatible map of towers](../LocalPerfectoid/Questions/Q18/TowerMap.lean) induces a continuous map of completed pairs by the universal property. When the source ring is perfectoid this gives the desired [factorization](../LocalPerfectoid/Questions/Q18/FactorTower.lean) for the target. No surjectivity of the comparison maps is needed. Applying this result twice gives [equivalence of perfectoidness](../LocalPerfectoid/Questions/Q18/OrbitComparison.lean). The two towers can have different numbers of connected components at every finite level.

### Towers with nonuniform stages

Suppose the transition homomorphisms of a tower of Tate rings are topological
embeddings. Write $U=\bigcup_i A_i^\circ$ inside the algebraic colimit and
choose a pseudouniformizer $\pi$ at the initial level. Equip the colimit with
the zero-neighbourhood basis $\pi^n U$. The preimage of each basis set at
stage $i$ is $\pi^n A_i^\circ$, since embeddings reflect power-boundedness.
The inclusions
$$
\pi A_i^\circ\subseteq A_i^{\circ\circ}\subseteq A_i^\circ
$$
identify the induced topology with the spectral topology. In particular
the separated completion of each stage in this topology is its
uniformization.

If $x$ in the colimit is power-bounded, its representative at any stage
is power-bounded for the spectral topology. Multiplication by $\pi$ makes
it topologically nilpotent, and spectral and original topologies have
the same topologically nilpotent elements. Thus $\pi x\in U$. As $U$ is
bounded, the colimit is uniform even before completion. The embeddings
of the spectral stages extend to closed embeddings of their
uniformizations in the separated completion, by uniform induction and
completeness. No reducedness, uniformity, completeness or separatedness
of the original stages is needed.

The [stage embeddings](../LocalPerfectoid/Questions/Q18/UniformTower.lean) and the universal property of uniformization now give compatible closed embeddings of $A_i^u$ whose union is dense. The [trace criterion](../LocalPerfectoid/Questions/Q18/UniformTrace.lean) applies to these stages. On the left we keep the original spectral completion of the algebraic colimit. For example, a nilpotent at any stage maps to zero in that completion.

For the [spectrum comparison](../LocalPerfectoid/Questions/Q18/Plus.lean) we continue using the original plus rings. Each stage map into the colimit is continuous and reflects topological nilpotence, since the spectral topology has the same topologically nilpotent elements as the original topology. These facts suffice to apply the direct-limit theorem for adic spectra. Completion gives the homeomorphism with the inverse limit and descent of rational opens. The [universal property on complete Hausdorff uniform pairs](../LocalPerfectoid/Questions/Q18/PairLift.lean) likewise needs no uniformity of the stages.

For finite étale sequences over a Tate ring $R$, suppose that the opposite of each transition is epic in the Galois category. These transitions are faithfully flat. A continuous splitting of the underlying finite projective module gives the [required embedding](../LocalPerfectoid/Questions/Q18/SpectralTotal.lean). A compatible map to another such sequence gives a [map of completed pairs](../LocalPerfectoid/Questions/Q18/SpectralAscent.lean). If the source completion is perfectoid, tensoring each original target algebra with it over $R$ gives the dense family of perfectoid images used above. This proves ascent without assuming that the maps on the uniformized levels are themselves finite étale.

For any continuous representation of the algebraic fundamental group of a connected affine Tate base, the [kernel and frame comparison](../LocalPerfectoid/Questions/Q18/KernelTotal.lean) follows from the same two maps. This extension starts from a representation or a tower. The construction starting from arbitrary small analytic étale sheaves above uses a complete Hausdorff stably uniform base.

## Tests on the original stages of arbitrary towers

Let $(A_i,A_i^+)$ be a sequence of complete Hausdorff Tate pairs with continuous transition maps $\sigma_{ij}$ preserving the plus rings. Let $B$ be the separated completion of the algebraic colimit in the lattice topology defined below. There is no finiteness, uniformity, reducedness or injectivity assumption on the stages or maps.

For every prime $p$, [perfectoid_iff_plus_trace and perfectoid_iff_powerTest](../LocalPerfectoid/Questions/Q18/PlusTrace.lean) identify perfectoidness of $B$ with each of the following two conditions. In each test choose a level $n$ and a pseudo-uniformizer $v\in A_n$. Write $v_j=\sigma_{nj}(v)$.

* **Power test.** Require $p\in v^p A_n^+$. For each $i\ge n$ and $a\in A_i^+$ some $j\ge i$ admits $b,c\in A_j^+$ with
  $$
  \sigma_{ij}(a)-b^p=v_j^p c.
  $$
* **Trace test.** Require $p\in v^{2p+2} A_n^+$. For each $i\ge n$ and $a\in A_i^+$ some $j\ge i$ admits an element integral over $A_j^+$ with trace $v_j$ in
  $$
  A_j[Z]/(Z^p-v_j^{2p}Z-\sigma_{ij}(a)).
  $$

The parameter choices in these two tests may differ. With maximal plus rings the trace test is the original problem statement's predicate. The [comparison with the frame and kernel towers](../LocalPerfectoid/Questions/Q18/OriginalTrace.lean) uses the original finite étale algebras even for a nonreduced complete Hausdorff connected Tate base.

### Small test parameters for arbitrary towers

Consider a tower of complete Hausdorff Tate pairs with continuous
transition maps preserving the plus rings. No uniformity, reducedness or
injectivity is needed at the stages. Let $L$ be the algebraic colimit,
$L^+$ the union of the images of the plus rings and $\pi$ the image of
a pseudouniformizer of the initial stage. Use the topology on $L$ with
basis $\pi^n L^+$ at zero.

If the image of a finite-stage element $x$ is topologically nilpotent
in the separated completion, then it is topologically nilpotent in $L$,
since the completion map induces the topology. In particular some positive
power of $x$ lies in $\pi L^+$. Represent its quotient by an element $c$
of a finite-stage plus ring. The identity $x^k=\pi c$ in the algebraic
colimit holds at a common later stage. There $c$ is power-bounded, so
$x$ is topologically nilpotent. Likewise, if the image of $a$ is a unit
in the completion, approximate its inverse by a finite-stage element $b$
so that $1-ab$ is topologically nilpotent there. At a later original
stage the same holds, and the geometric series shows that $a$ is a unit.

Suppose the completion is perfectoid at $p$. Take the second compatible
root $w$ of a perfectoid pseudouniformizer. Its $p^3$-rd power divides
$p$ in the power-bounded subring. Since $p^3\geq 2p+3$ even for $p=2$,
approximation modulo $w^2$ by an element $a$ of a finite stage gives
$p=a^{2p+3} z$ in the completion with $z$ power-bounded. Indeed
$a=w(1+w t)$ and $1+w t$ is a unit of the power-bounded subring.

Write $v$ for the image of $a$ at a stage where it becomes invertible.
Then $e=pv^{-(2p+2)}$ is defined in the original ring. Its image in the
completion equals $a z$, hence is topologically nilpotent. At a common
later stage $v$ and $e$ are topologically nilpotent, so $v$ is a
pseudouniformizer, $e$ belongs to the prescribed plus ring, and the
identity $p=v^{2p+2}e$ holds there.

### A congruence in the colimit

For any $k$ such that $p\in v^k A_n^+$, perfectoidness gives roots modulo $v^k$ in the integral subring $L^+$ of the algebraic colimit. This is [reflection of Frobenius from completion](../LocalPerfectoid/Questions/Q20/Reverse.lean). Represent a root and its error coefficient at one common stage. An equality in the colimit holds at some further stage, including when the transition maps have kernels. Conversely the finite-stage equations imply the equations in $L^+$ because each element has a representative after $n$. For $k=p$ this gives perfectoidness of the completion by integral closedness and the [completion theorem](../LocalPerfectoid/Shared/PerfectPolyCompletion.lean). See [LateRoots.lean](../LocalPerfectoid/Questions/Q18/LateRoots.lean).

For $k=2p+2$ use the root equations twice. Move both to a common later stage. The plus ring is open and closed in the original complete Tate ring. Hence $1+v_j r$ is invertible in it for $r\in A_j^+$ by the geometric series. The [two-root calculation](../LocalPerfectoid/Questions/Q18/TwoRoots.lean) now gives the integral trace witness. In the other direction the calculation below implies the power test directly at the stage of each trace witness. This [sufficiency argument](../LocalPerfectoid/Questions/Q18/FiniteTest.lean) even allows incomplete stages.

### Scalar extension and nilpotents

An [arbitrary homomorphism](../LocalPerfectoid/Questions/Q18/TraceMap.lean) carrying the chosen integral subring into the new
one transports a trace witness. The auxiliary algebra after scalar extension
is the quotient by the transported polynomial. The tensor image of the
witness stays integral, and the trace of multiplication commutes with scalar
extension of the finite free algebra. This applies even to a noninjective
homomorphism. The formal theorem `HasTrace.map` allows all natural numbers
as exponents. If no finite basis exists, Mathlib's trace is zero and the
parameter must therefore be zero, so zero itself gives a new witness.

For prime $p$, [trace_to_root_general](../LocalPerfectoid/Questions/Q18/TraceGeneral.lean) removes reducedness from
`trace_to_root_mod`. Integral dependence over a subring can be tested
modulo the nilradical. Lift a monic annihilator over the image subring
to a monic polynomial over the original subring. Its value upstairs is
nilpotent, so a power of the polynomial annihilates the original element.
Consequently the image of a relatively integrally closed subring in the
reduction is relatively integrally closed. Transport the witness there
and lift the resulting approximate root b to the subring. Since π is
invertible upstairs, write a − bᵖ = πᵖc there. The reduction of c is the
prescribed integral coefficient by cancellation, hence c belongs to
the original subring as well.

### Independence of integral subrings

Use arbitrary compatible integral subrings and any pseudouniformizer on
the initial level to define the lattice topology. In a uniform Huber target
a compatible family of continuous maps takes this entire lattice into a
single bounded set, the power-bounded subring. Indeed every element of the
lattice has an integral representative at some level, and a continuous
map out of a Tate ring preserves power-boundedness. The image of the initial
parameter is topologically nilpotent. Thus a sufficiently high power of
that image times the bounded set lies inside any given neighborhood of
zero. This proves continuity of the induced map on the algebraic direct
limit. If the target is complete Hausdorff, the map extends uniquely over
the separated completion.

[Apply continuity](../LocalPerfectoid/Questions/Q18/ChangePlus.lean) in each direction to the identity of the algebraic direct
limit with the two choices of topology. Its completion is a topological
ring isomorphism preserving the image of every finite level. In particular
perfectoidness is independent of both choices, even for noninjective
transitions and nonuniform stages. The comparison concerns the topological
rings. The corresponding integral subrings and spectra may depend on the
choice of integral subrings at finite levels.

## A prescribed total ring

Let $(B,B^+)$ be a complete Hausdorff Tate pair receiving compatible maps
$u_i$ from the complete Hausdorff Tate pairs $(A_i,A_i^+)$ of the tower.
Suppose the union of their images is dense in $B$. Assume also that for
each compatible path of adic points, its projection at each level lies
in the image of $\operatorname{Spa}(B,B^+)$ at that level. The lifting
point may depend on the level. This holds for an inverse limit of spectra
and also whenever each projection is surjective.

Theorem `perfectoid_iff_prescribed` characterizes perfectoidness of $B$
by the trace test on the original rings together with boundedness of
$$
  M=\bigcup_i u_i(A_i^+) \subseteq B.
$$
Theorem `perfectoid_iff_prescribed_plus` uses the given integral subrings
for the trace test too.

Let $L$ be the algebraic colimit and $L^+$ its lattice of integral images.
If $u_i(a)\in B^+$, every adic point of the canonical completion evaluates
$a$ at most one, by the hypothesis on projections. Thus its image belongs
to the completed plus ring. The map to the separated completion induces
the topology on $L$, and $L^+$ is open and closed. Hence $a$ represents
an element of $L^+$, so $u_i(a)\in M$. Since $B^+$ is open and closed
and the entire union is dense, $B^+=\overline M$.

Boundedness of $M$ is therefore equivalent to uniformity of $B$, since
a pseudouniformizer times $B^\circ$ lies in $B^+$. In this case the
finite-stage representatives satisfy the same integrality test in $B$
and in the canonical completion. The dense uniform comparison gives a
topological ring isomorphism preserving each level map. It preserves
both plus rings by density and their being open and closed. Applying
the canonical criterion now proves the asserted equivalence.

## The literal space of vectors

The ramification comment in [Problem 18](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_18)
suggests the trivializing tower. There is a second interpretation in
which a finite level represents all sections of the local system modulo
a power of the prime, including the zero vector. For this interpretation
the answer is independent of monodromy.

Let `S` be a complete Hausdorff stably uniform Tate pair. Start with
abelian sheaves on its small analytic étale site satisfying the same
cofinal local freeness and reduction quotient conditions as
`completed_frames`. The local rank may vary. The theorem
`ScottishEighteen.Affinoid.completed_vectors` constructs a tower of
finite étale surjections and shows that its completed pair is perfectoid
exactly when the base is perfectoid. The finite-level trace test for
this tower is also equivalent to perfectoidness of the base.

Each finite sheaf is represented by descending its underlying finite
sets of local labels. In local coordinates reduction is surjective on
sections, hence the corresponding transition is surjective on adic
points. The tower represents the compatible vectors naturally on all
small étale test objects. Whenever the completed pair is sheafy its
adic space represents that same sheaf, in particular over a perfectoid
base.

The zero vectors give compatible sections. Even before establishing
sheafiness at infinity they induce a continuous retraction of complete
Huber pairs by the universal property of the completed tower. Its image
is the entire base, so the dense-perfectoid-images theorem gives descent.
For the converse the structural map factors through the perfectoid base
itself, and finite étale ascent followed by dense images gives the
perfectoid completed union. This proof applies to any such tower
with a compatible section (`perfectoid_iff_of_section`).
