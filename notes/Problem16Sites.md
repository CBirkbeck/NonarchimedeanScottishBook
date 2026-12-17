# Problem 16. Transporting a diamond atlas between sites

An atlas for a v-sheaf gives lifts of sections v-locally. To use the same atlas on the pro-étale site one needs pro-étale local lifts. The following comparison isolates the descent theorem needed for this step.

## A comparison without a descent hypothesis

Work on all perfectoid spaces in characteristic $p$, with the [topologies induced by the affinoid basis](../LocalPerfectoid/Questions/Q16/PerfSite.lean). An [effective atlas](../LocalPerfectoid/Questions/Q16/PerfAtlas.lean) consists of affinoid charts $U_i$ with sections which generate the sheaf locally. For every $i,j$ the functor of pairs of maps to $U_i,U_j$ giving equal sections must be represented by a perfectoid space with pro-étale projections. The [relation condition](../LocalPerfectoid/Questions/Q16/PerfPair.lean) tests all perfectoid spaces.

**Theorem.** A v-sheaf $Y$ has such an atlas if and only if there exists a pro-étale diamond $X$ with a map of presheaves $X\to Y$ which is injective on every test space and v-locally surjective.

This is [`diamond_iff_pro_model`](../LocalPerfectoid/Questions/Q16/AtlasComparison.lean). Take an atlas of $Y$. On a test space $T$, let $P(T)$ be the set of pairs $(i,a:T\to U_i)$ modulo equality of their images in $Y(T)$. The [raw quotient](../LocalPerfectoid/Questions/Q16/PerfPresentation.lean) injects into $Y$. Sheafify $P$ for the pro-étale topology to obtain $X$. The map to $Y$ extends since $Y$ is also a pro-étale sheaf. The extension remains injective. Indeed, represent two sections of $X$ locally by elements of $P$, compare them there and use separatedness of $X$.

The unit of sheafification makes the charts cover $X$ pro-étale locally. Injectivity on tests shows that their relation in $X$ is exactly their original relation in $Y$. This proves that $X$ is a pro-étale diamond. The original v-covering property gives v-local surjectivity of $X\to Y$.

Conversely, first lift a section of $Y$ v-locally to $X$, then lift it pro-étale locally to a chart. Transitivity gives a v-cover. Sectionwise injectivity again preserves the represented relations.

## Where descent enters

For the usual sites apply [Scholze, *Étale cohomology of diamonds*, Proposition 11.9](https://people.mpim-bonn.mpg.de/scholze/EtCohDiamonds.pdf#page=56). To use the presentation definition there, take the disjoint union of the affinoid charts and the disjoint union of the represented pairwise relations. A map to a disjoint union locally lands in a summand. Thus the sheaf quotient is the sheafification of the raw quotient above. Conversely, refine a presentation by affinoid opens of its source and restrict the relation to the corresponding pairs of opens.

By that proposition $X$ is a v-sheaf. Locally chosen lifts into $X$ agree on overlaps by injectivity, so they glue to a unique lift on every test. Hence $X\to Y$ is an isomorphism of presheaves. In the reverse direction a pro-étale covering is a v-cover. Consequently the full subcategories of diamonds in presheaves agree, including their morphisms. A categorical quotient in diamonds has the same universal property in both descriptions.

Lean proves [`comparison_of_descent`](../LocalPerfectoid/Questions/Q16/AtlasComparison.lean) with v-descent of pro-étale diamonds as an explicit input. The invocation of Scholze's theorem and comparison with his site conventions are mathematical arguments here. The [quotient criteria](../LocalPerfectoid/Questions/Q16/PerfQuotient.lean) and [faithful order-two examples](../LocalPerfectoid/Questions/Q16/ActualAction.lean) are checked on each site separately.

## Ambient quotients

The ambient v-sheaf quotient of an action on a diamond is the v-sheafification of the pro-étale sheaf quotient, by the two universal properties. If the latter is a diamond, it is already a v-sheaf. The converse for finite group actions needs a separate comparison of the orbit relations. See the [geometric argument in the quotient note](review/Problem16.md). The proof above alone does not show that an arbitrary ambient quotient is unchanged by sheafification.
