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

The argument addresses binary descent of affinoid data. It leaves the passage from target-local presentations of arbitrary finite étale morphisms of adic spaces to these data, the gluing of the resulting adic isomorphisms, and the comparison with general local systems on the étale site.
