# Problem 18. Finite étale descent on Laurent cuts

All results below are in `ScottishEighteen.Patch`. Let $A$ be a complete Hausdorff stably uniform Tate ring. Write $B$, $C$ and $D$ for its completed Laurent localizations at $|f|\leq 1$, $1\leq |f|$ and $|f|=1$ respectively. Denote the maps to $D$ by $p$ and $q$.

## Generating sections

The sequence $0\to A\to B\oplus C\to D\to 0$ is strictly exact by Problem 9. The map $q$ has dense image since the right ring already contains $f^{-1}$. Every maximal ideal of $A$ is the support of an adic point, which lifts to one of the two localizations. These properties are proved for the actual rings in `laurent`.

Let $M$ and $N$ be modules on the two pieces with an identification of their base changes to $D$. If $M$ is finite, the projections of matching pairs generate $M$ over $B$. This is `surjective_left`. It uses neither projectivity nor a module topology on $M$ or $N$.

Indeed, choose a pseudo-uniformizer $t$ of $A$, also denoting its images by $t$. Openness of the difference gives a fixed integer $d$ with $t^dD^\circ\subseteq p(B^\circ)-q(C^\circ)$. In the common overlap module, approximate the images of generators $m_i$ of $M$ by images of $n_i\in N$ with errors
$$
m_i-n_i=t^{d+1}\sum_j E_{ij}m_j,\qquad E_{ij}\in D^\circ.
$$
This uses only the density of $q$, by writing the finitely many vectors involved in the chosen generators. For a fixed $i$ start with $s_0=E_{i*}$ and choose rows $a_k,c_k$ with power-bounded entries satisfying
$$
p(a_k)-q(c_k)=t^d s_k,\qquad s_{k+1}=-q(c_k) E.
$$
The rows $s_k$ stay integral. The sums $b=\sum t^{k+1}a_k$ and $c=\sum t^{k+1}c_k$ converge and have topologically nilpotent entries by uniformity. The relation
$$
p(b)-q(c)+t^{d+1}q(c)E=t^{d+1}E_{i*}
$$
gives a matching pair $(m_i-\sum b_jm_j,n_i-\sum c_jn_j)$. Matrix Nakayama on the quotient by the span of projections finishes the argument.

## Finite étale algebras and pairs

This proves Tau Ceti's `UniversalPatching` hypothesis. Its module patching results now give finite projectivity of the matching module and the two base change isomorphisms for finite projective data. A map between flat modules is an isomorphism if it becomes one on both pieces, by applying the two tensorized exact sequences and observing that the map on the overlap is also invertible. Apply this to the projective trace form. Its perfectness on both pieces implies étaleness of the glued finite projective algebra. Theorems `detect`, `descend` and `glue` do this without assuming flatness of either localization.

For Huber pairs, `rational_represents` verifies the universal property of each rational restriction for morphisms to complete Hausdorff pairs. The preimage of such an open therefore gives a completed pushout. Along a finite étale map of pairs the completed pushout over a complete Hausdorff Tate base is the ordinary tensor product with finite module topology and integral closure of the specified plus ring. This is `pair_change`, with the converse in `recover`. The theorem `pair_glue` constructs a complete Hausdorff stably uniform finite étale pair over the original base whose two restrictions are the given pairs and whose ring is their equalizer. Stable uniformity of the result uses Problem 9.

The theorem `laurent_square` constructs this diagram on every Laurent cover of a given pair. In `Square.glue` the only overlap data are an identification of the restrictions of the two finite étale pairs over the original base, expressed by a common representing pair with the two compatible restriction maps. The theorem constructs the map from the overlap coordinate pair and recovers both restriction properties of the glued pair.

## Global presentation of finite étale adic covers

Let $S=(A,A^+)$ be a complete Hausdorff stably uniform Tate pair, and let $Y\to X=\operatorname{Spa}(S)$ be a finite étale morphism of adic spaces in Tau Ceti's target-local sense. Then $Y$ is affinoid and, over $X$, is the spectrum of a finite étale Huber pair over $S$. Theorem `ScottishEighteen.Patch.Chart.presentation` proves this including disconnected and empty bases. By `ScottishEighteen.Affinoid.covers_iff`, the full subcategory used for the geometric fibre functor consists exactly of all finite étale morphisms to $X$. Consequently the earlier classification on a connected base applies to that entire category.

We prove a slightly more flexible claim on a rational open $V$ of $X$. For every stably uniform affinoid chart mapping isomorphically onto $V$, the entire inverse image of $V$ in $Y$ admits a finite étale pair presentation over the chart. The quantification over all such charts avoids choosing identifications between different presentations of a rational domain. The proof uses the following steps.

* By the target-local definition, each point has a neighbourhood over which a finite étale pair model is given. Any rational open contained in this neighbourhood satisfies the claim by the rational preimage property, completed pushout and full faithfulness for affinoid adic spaces. This is `Model.refine` and `leaf`. The auxiliary neighbourhood chart only needs to be sheafy.
* To descend the claim across a Laurent cut, choose local models over both halves. A rational preimage on one side represents the intersection inside the original $Y$. It is also the rational restriction of the other side by uniqueness of open immersions with a given image. This constructs compatible overlap data for `Square.glue`. The resulting finite étale pair is stably uniform by Problem 9. On its spectrum the two open immersions into $Y$ agree on the overlap and their images intersect exactly in the overlap image. Gluing the maps and their local inverses produces an open immersion identifying the entire prescribed preimage. The main statements are `Model.common`, `Overlap.open_map` and `step`.
* In the Laurent refinement tree of Problem 9 the comparison involves two functions whose common denominator is bounded away from zero. In any representing chart this denominator is a unit, by detection at supports of adic points. Hence each branch comparison is an ordinary Laurent cut in the chart. Theorem `cuts` and the refinement tree now give `global_model`. The empty case follows separately from the uniqueness of maps out of the empty sheafy space.

This supplies the geometric passage from locally presented finite étale maps to the category used in the monodromy theorem. The [finite étale site argument](Problem18Adic.md#from-sheaves-on-the-finite-étale-site-to-the-analytic-frame-tower) now builds the frame tower directly from sheaves. The comparison with the full étale site is separate.
