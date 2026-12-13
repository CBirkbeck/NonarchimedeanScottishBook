# Problem 16. A categorical quotient can exist without a diamond sheaf quotient

Here is a family of involutions on quasi-compact perfectoid spaces for which the two questions in [Hansen's Problem 16](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_16) have different answers. It complements the example [without a categorical quotient](Problem16.md#5-an-involution-without-a-categorical-quotient). In the separating example the categorical quotient is even affinoid perfectoid. The final two sections of the proof give a descent lemma and generalize the criteria to a class of finite group actions on spaces glued from arbitrary profinite charts. The arguments about diamonds below are proposed proofs for review. The classification of the possible topological equalizers and the strict separation of its two criteria are checked in Lean.

## Two criteria

Let $I$ be any ideal of subsets of $\mathbb N$ containing the finite sets. Allow the improper ideal. Put
$$
 I^\perp=\{J\subseteq\mathbb N:\ |S\cap J|<\infty\text{ for all }S\in I\},
 \qquad H_J=\{S\subseteq\mathbb N:\ |S\cap J|<\infty\}.
$$
Write $S\subseteq^* T$ when $S\setminus T$ is finite. An ideal has a greatest member modulo finite sets if it contains an $A$ with $S\subseteq^* A$ for every member $S$.

**Theorem.** The space $X_I$ and involution below satisfy the following equivalences.

| Quotient property | Necessary and sufficient condition |
| --- | --- |
| The pro-étale sheaf quotient is a diamond | $I$ has a greatest member modulo finite sets |
| The v-sheaf quotient is a diamond | Same condition |
| A categorical quotient exists in diamonds | $I^\perp$ has a greatest member modulo finite sets |

These statements hold both absolutely and over a fixed rank-one algebraically closed perfectoid point $D$ in characteristic $p$. In particular, if $I$ is proper and every infinite subset of $\mathbb N$ has an infinite subset in $I$, only the categorical quotient exists in diamonds.

## Construction

Use the conventions of [Problem16.md, §5](Problem16.md#5-an-involution-without-a-categorical-quotient) for profinite spaces over $D$. We use [Scholze, *Étale cohomology of diamonds*](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf), abbreviated [S], especially Lemma 7.19, Corollaries 7.22 and 10.6, and Propositions 11.3 and 11.9. A profinite set $T$ denotes also the affinoid pro-étale perfectoid space $D\times\underline T$. In this setting finite jointly surjective families of profinite maps give both pro-étale and v-covers. Every continuous map between profinite sets induces a pro-étale morphism.

Take $K=\beta\mathbb N$, the ultrafilters with their Stone topology. Write $F=K\setminus\mathbb N$ for the closed remainder and
$$
 K_S=F\cup S=F\cup\overline S,\qquad
 U_I=\bigcup_{S\in I}\overline S.
$$
Here $\overline S$ is clopen, with principal points precisely $S$. The open $U_I$ contains every principal point.

Make a profinite space $A$ from two sheets of $K$ by identifying the copies of $F$ pointwise. Indeed, the relation on $K\amalg K$ is closed, so $A$ is compact Hausdorff. Distinct base coordinates are separated by inverse images of clopens of $K$, and distinct points over the same coordinate are isolated. The swap $\tau$ of the sheets is continuous. Let $B\subseteq A$ be the inverse image of $U_I$. Glue two copies of $A$ as perfectoid spaces along $B$ via $\tau$, obtaining $X_I$. Interchanging the two copies by the identity on their coordinates gives an involution $\sigma$ since $\tau^2=1$. This last interchange is the action being quotiented. If $I$ is proper, $U_I$ is dense and noncompact by the finite subcover criterion, so $X_I$ is quasi-compact and non-quasi-separated.

For any sheaf $Y$ in either topology, an invariant map $X_I\to Y$ is the same as a pair of maps $y_+,y_-:K\to Y$ agreeing on $K_S$ for all $S\in I$. Indeed, invariance first identifies the maps on the two copies of $A$. Descent from its two sheets requires agreement on $F$, and gluing across $B$ adds agreement on every $\overline S$ for $S\in I$. Together these amount to agreement on $K_S$, by the two-piece closed cover.

On $K\amalg K$ the quotient relation therefore consists of the diagonals on the two sheets and the same subobject
$$
 E_I=\bigcup_{S\in I}K_S\ \subseteq K
$$
in each direction across the sheets, keeping the coordinate in $K$ fixed. The union is taken in sheaves. This is an equivalence relation since two successive crossings compose to an identity. Its effective sheaf quotient has exactly the mapping property just proved. For each $T\subseteq\mathbb N$ the map $K_T\to K$ factors through $E_I$ exactly when $T\in I$. Indeed, a local factorization gives a cover of $K_T$ through members of the union. Quasi-compactness in the covering condition gives finitely many such members whose images cover $K_T$. Thus $T$ is contained in a finite union of members of $I$. This argument works in either topology.

## What a diamond target forces

Let $Y$ be a diamond and let $y_+,y_-$ agree on $F$ and over each principal point. If needed, replace $Y$ by $Y\times D$ and include the same structure map on both sheets. This leaves their equalizer unchanged. Define
$$
 H(y)=\{S\subseteq\mathbb N:\ y_+|_{K_S}=y_-|_{K_S}\}.
$$
We claim $H(y)=H_J$ for some $J$. No quasi-separatedness of $Y$ is needed.

Choose a quasi-pro-étale atlas $W\to Y$ with strictly totally disconnected summands. Both maps from $K$ lift to $W$. Indeed, the pullback is a pro-étale cover which can be refined by a finite union of affinoid pro-étale opens, giving a profinite surjection $V\to K$ by [S, §7]. It splits by choosing lifts of the natural numbers and extending continuously to $\beta\mathbb N$. The composite back to $K$ is the identity by density. With these two lifts, the equalizer is represented by the perfectoid space
$$
 L=K\times_{W\times_D W}(W\times_Y W).
$$
The atlas relation is perfectoid by [S, §11]. The projection $e:L\to K$ is a monomorphism. On each affinoid open of $L$ it is a quasi-compact injection into the strictly totally disconnected space $K$. Thus that open is a closed profinite subset of $K$ by [S, 10.6 and 7.22], since the base topology here is already profinite. Consequently $L$ is locally profinite over $D$. On points $e$ is a continuous bijection. Injectivity follows from the monomorphism, since all points are $D$-points, and surjectivity follows from the assumed agreements. In particular $L$ is Hausdorff. This bijection need not be a homeomorphism.

For a closed $C\subseteq K$, equality on $C$ means a continuous lift of $C$ to $L$, equivalently compactness of $e^{-1}C$. The reverse implication uses the compact-to-Hausdorff continuous bijection onto $C$. Choose a compact neighbourhood $N$ of the compact $e^{-1}F$. Put
$$
 J=\{n\in\mathbb N:e^{-1}(n)\notin\operatorname{int}N\},
$$
where $e^{-1}(n)$ denotes the unique point above $n$. Then
$$
 e^{-1}C\text{ is compact}\quad\Longleftrightarrow\quad C\cap J\text{ is finite}.
$$
Indeed the part outside $\operatorname{int}N$ is closed in the inverse image and consists of isolated points. Conversely, if this part is finite the inverse image is a closed subset of a compact set enlarged by finitely many points. Taking $C=K_S$ proves the claim.

## Realization and universal properties

Every $H_J$ occurs. Give $L_J=K_{\mathbb N\setminus J}\amalg\coprod_{n\in J}\{n\}$ its disjoint union topology. The continuous bijection $L_J\to K$ induces a pro-étale monomorphism over $D$. The injectivity on sheaves follows by checking intersections of its disjoint profinite summands in $K$. On $K\amalg K$ take the diagonal on each sheet and use $L_J$ in both directions between sheets. This is a pro-étale equivalence relation. Composition with identities is immediate, and two crossings compose via the common map to $K$. Its effective quotient $Y_J$ is a diamond. The support ideal of the two maps into $Y_J$ is $H_J$. Indeed a compact family lifts exactly when its image meets $J$ finitely.

The cross relation $L_J$ is the sheaf union of the $K_S$ for $S\in H_J$ in both topologies. Each $K_S$ lifts by separating off its finitely many isolated points in $J$. Conversely the compact summand and each isolated point of $L_J$ belong to this union and cover $L_J$. Thus $Y_J$ also gives the v-quotient of this relation, by [S, 11.9] and v-sheafification.

If the sheaf quotient for $X_I$ is a diamond, the calculation of $E_I$ and the target constraint imply $I=H_J$ for some $J$. Conversely such an equality gives the sheaf quotient $Y_J$ by the preceding paragraph. The equality holds for some $J$ precisely when $I$ has a greatest member modulo finite sets. One can take the complement of $J$ as that member, and conversely use the complement of any greatest member as $J$.

The map $X_I\to Y_J$ exists with the stated coordinates precisely for $J\in I^\perp$. Every invariant map into any diamond has $H(y)=H_J$ for such a $J$ and factors uniquely through $Y_J$ by descent. For two test quotients the comparison respecting the maps from $X_I$ is determined by
$$
 H_J\subseteq H_M\quad\Longleftrightarrow\quad M\subseteq^* J.
$$
For necessity test the complement of $J$. For sufficiency use $S\cap M\subseteq (S\cap J)\cup(M\setminus J)$. A greatest $J$ in $I^\perp$ modulo finite sets therefore gives the categorical quotient $Y_J$. Conversely a categorical quotient has some $H_J$ as its support ideal. It maps to all $Y_M$ with $M\in I^\perp$, so $J$ must dominate them all by the comparison formula. This proves the theorem.

## A strict separation

Fix a free ultrafilter $u$ on $\mathbb N$ and let $I=\{S:S\notin u\}$. Then $U_I=K\setminus\{u\}$, so the two affinoids making up $X_I$ are glued away from a single point. Every infinite set contains an infinite member of $I$, since it contains two disjoint infinite subsets and at most one belongs to $u$. Hence $I^\perp$ consists exactly of the finite sets. The categorical quotient is $Y_\varnothing=K$, with the evident projection from both copies of $A$.

On the other hand $I$ is proper and cannot equal $H_J$. If it did, $J\in I^\perp$ would be finite and $I$ would be the whole power set. Thus neither sheaf quotient is a diamond. The two sheets still differ as maps from the single profinite test $K$ to each sheaf quotient, although they agree at every point. Every map to a diamond forces them to agree on $K$ itself.

## A descent lemma without projectivity

The following extension permits arbitrary profinite bases. Its conclusion concerns **equalizers of two maps to a diamond**. A general sub-v-sheaf of a profinite perfectoid need only be a filtered union of compact subobjects [S, 10.5]. Inferring local compactness from a monomorphism of diamonds alone would be unwarranted.

**Lemma.** For any profinite $K$ over $D$ and any pair $a,b:K\to Y$ into a diamond, the sheaf equalizer is a perfectoid space pro-étale over $D$, associated to a locally compact Hausdorff totally disconnected space $P$. The map $P\to K$ is continuously injective. There is no quasi-separatedness hypothesis on $Y$.

*Proof.* As before one can replace $Y$ by $Y\times D$. Choose a common profinite surjection $f:V\to K$ on which both maps lift to a perfectoid atlas of $Y$. Take the fiber product over $K$ of the two finite affinoid refinements used above. The equalizer over $V$ is a perfectoid space $L$ by the same pullback of the presenting relation. We stress two points in passing to ordinary topology.

1. Each affinoid open of $L$ maps monomorphically into $V$. By the proof of [S, 10.5] it maps by a v-cover onto its pro-constructible generalizing image, which in $V$ is an ordinary closed profinite subset. A monomorphism which is a v-cover is an isomorphism of v-sheaves. This argument needs compactness only on the chosen open. Hence $L$ is locally profinite over $D$. Its points all admit unique $D$-valued lifts over $D$, so the monomorphism gives a continuous injection $e:|L|\to V$ and makes $|L|$ Hausdorff.
2. Products of these locally profinite spaces over profinite spaces are computed topologically. This follows on compact opens by [S, 7.22] and then by gluing. The equalizer over $K$ is already a sheaf, so its pullback to $V$ has descent data. In particular there is continuous transport
$$
 t:|L|\times_K V\longrightarrow |L|,\qquad e(t(x,v))=v .
$$
Here $f(e(x))=f(v)$. Continuity comes from the morphism of perfectoid spaces induced by the descent datum. No topology on the image of $|L|$ in $V$ has been presumed.

Let $q:|L|\to P$ be the topological quotient by equality of $fe$. It has an injective continuous map to $K$, so is Hausdorff and totally disconnected. The quotient map $q$ is proper. For a closed $C\subseteq |L|$, the saturation $q^{-1}q(C)$ is the projection of $t^{-1}(C)$ from the closed subspace $|L|\times_K V\subseteq |L|\times V$. This projection is closed by compactness of $V$. Each fiber of $q$ over $q(x)$ is the image under $t(x,-)$ of the compact fiber $f^{-1}(f(e(x)))$. This proves closedness and compactness of fibers. To see that $P$ is locally compact, take a compact neighbourhood $N$ of one such fiber. The complement of $q(|L|\setminus\operatorname{int}N)$ is open around the chosen point and contained in $q(N)$.

By [S, 7.22] the locally profinite $P$ defines a perfectoid space over $D$. The map $P\to K$ is a monomorphism, as can be checked on products of compact opens using the continuous injection. The map $L\to P$ is a pro-étale cover. Indeed inverse images of compact opens are compact by properness and the maps on those profinite spaces are surjective. The map to $K$ therefore factors through the sheaf equalizer by descent along $L\to P$. Conversely $L$ also covers that equalizer by base change of $V\to K$, and $L\to K$ factors through $P$. The two subobjects of $K$ coincide. $\square$

## A broader finite-group criterion

Let a finite group $G$ act continuously on an arbitrary profinite $K$. Write $F=K^G$ and $M=K\setminus F$. Assume the stabilizer subgroup is locally constant on $M$. This holds for every involution and, more generally, for every group of prime order. Let $U\subseteq K$ be a $G$-stable open containing $M$.

Glue copies $K_h$ for $h\in G$ along $U$ by identifying $x$ in copy $h$ with $k^{-1}h x$ in copy $k$ for $x\in U$. The left action on the labels with coordinates unchanged defines an action on the glued perfectoid space $X$. Thus invariant maps from $X$ into any sheaf are exactly maps $y:K\to Y$ invariant on $U$. In the two-sheet construction above one uses $A$ for this $K$, the sheet swap for the action on $K$, and $B$ for $U$.

Work in the algebra of $G$-invariant clopens of $M$. Define
$$
 \mathcal I=\{S:\overline S^{\,K}\subseteq U\},\qquad
 \mathcal I^\perp=\{J:S\cap J\text{ is compact for every }S\in\mathcal I\}.
$$
These are ideals containing all invariant compact clopens. Order the clopens modulo compact subsets, so that $S\leq^* T$ means $S\setminus T$ is compact.

**Theorem.** Either sheaf quotient is a diamond exactly when $\mathcal I$ has a greatest element modulo compact subsets. A categorical quotient exists exactly when $\mathcal I^\perp$ has such an element. If $U$ is a countable union of compact sets, these two conditions are equivalent.

The first criterion also has a direct geometric form. The subset of fixed points lying in $U$ and approached by moved points must be compact. Equivalently, one tests compactness of
$$
 Z=F\cap U\cap\overline M^{\,K}.
$$

*Proof.* For an invariant map with restriction $y:K\to Y$, measure the family
$$
 H(y)=\{S:\ y\text{ is }G\text{-invariant on }F\cup S\}.
$$
Here $F\cup S$ is closed in $K$. This family contains $\mathcal I$ by the finite closed cover by $F$ and $\overline S^{\,K}$ for $S\in\mathcal I$.

For the orbit map in either sheaf topology, $H(y)=\mathcal I$. In fact the relation on $K$ consists of the diagonal and the graphs of the group elements over $U$, with union taken in sheaves. This is an equivalence relation by stability of $U$, and its quotient has the mapping property above. If $S\in H(y)$, for each $g$ the graph of $g$ over $F\cup S$ is covered by this relation. By quasi-compactness in the covering condition, finitely many compact clopens in $U$ suffice to contain the sources of the nonidentity arrows in that graph. Taking all $g$, their union contains $S$ because every point of $M$ is moved by some $g$. Hence $\overline S^{\,K}\subseteq U$.

For a diamond $Y$, impose simultaneous equality of $y(gx)$ and $y(x)$ for all $g$ using the two maps $K\rightrightarrows \prod_{g\in G}Y$ [S, 11.4]. The lemma gives a locally profinite equalizer $e:P\to K$. It is bijective on points because $y$ is invariant on $U$ and $F$ is fixed. Over $M$ it is an isomorphism, and $e^{-1}F$ is compact. The group acts on $P$ by the simultaneous equality condition. Choose a compact open neighbourhood $N$ of $e^{-1}F$ and replace it by the union of its translates. Its complement corresponds under $e$ to an invariant clopen $J$ of $M$. For any invariant clopen $S$ of $M$, the inverse image of $F\cup S$ is compact exactly when $S\cap J$ is compact, by splitting it into its two clopen parts inside and outside $N$. Consequently
$$
 H(y)=\mathcal H_J=\{S:S\cap J\text{ is compact}\},
 \qquad J\in\mathcal I^\perp .
$$

For each $J\in\mathcal I^\perp$, build the following relation $R_J$ on $K$ with its indicated topology.

* Take the compact subspace of $K^2$ consisting of the entire diagonal and the orbit relation over $K\setminus J$.
* Add as a separate summand all nonidentity orbit arrows over $J$, with the subspace topology from $J^2$.

Over $J$ the diagonal is clopen in the ordinary orbit relation. Indeed, on every group graph its inverse image is clopen by local constancy of the stabilizer, and the finitely many graphs are closed and cover. Thus the second summand is locally profinite. The relation over $J$ with the displayed topology agrees with the ordinary orbit relation there. Composition is continuous on the compact summand of arrows and on the full restriction over $J$. These two open domains of composable pairs cover, since a pair involving a nonidentity arrow over $J$ lies entirely over $J$. Inversion is continuous as well. The projections are pro-étale and the map to $K^2$ is monomorphic by the profinite description on compact opens. This gives a diamond $Y_J=K/R_J$.

For the projection to $Y_J$ the support family is exactly $\mathcal H_J$. For necessity, each of the finitely many lifted graphs on $F\cup S$ has compact inverse image of the second summand, which is clopen. The union of these inverse images is $S\cap J$. For sufficiency split $F\cup S$ into the closed parts $S\cap J$ and $(F\cup S)\setminus J$. The group graphs lift continuously on each part. In particular the projection is invariant on $U$, since $U$ is covered by stable compact clopens $C$ with $C\cap M\in\mathcal I$, and hence gives a map from $X$.

A map $y$ invariant on $U$ descends through $Y_J$ exactly when $\mathcal H_J\subseteq H(y)$. Indeed, the nontrivial direction requires agreement on the arrows of $R_J$. Over $K\setminus J$ this follows by testing $S=M\setminus J$, and over $J$ it follows from invariance on $U$. On the compact summand the diagonal and the finitely many compact graphs give a jointly surjective cover. On the second summand the corresponding graph pieces are closed and cover, and the same argument applies on each compact open. Thus equality holds as morphisms of sheaves.

As before, $\mathcal H_J\subseteq\mathcal H_T$ exactly when $T\leq^* J$, by testing $M\setminus J$ and using compactness of closed subsets of compact sets. If $\mathcal I=\mathcal H_J$, the preceding descent test also applies to the orbit map into the sheaf quotient itself. Indeed agreement on the graph pieces uses only the sheaf property. The two quotients then agree by their mapping properties, using [S, 11.9] for the v-topology. Conversely a diamond sheaf quotient forces this equality of ideals. Having $\mathcal I=\mathcal H_J$ is equivalent to having $M\setminus J$ as a greatest element modulo compact sets. For the categorical quotient apply the comparison formula to all $J\in\mathcal I^\perp$, just as for the two sheets.

To see the geometric form, if $Z$ is compact choose a stable compact clopen $C\subseteq U$ containing $Z$. For $S\in\mathcal I$, the closure of $S\setminus C$ in $K$ lies in $U$, misses $C$ and therefore misses $F$. Since $S$ is closed in $M$, this proves $S\setminus C$ compact. Thus $C\cap M$ is greatest modulo compact sets. Conversely, let $A\in\mathcal I$ be greatest modulo compact sets. If $z\in Z$, choose a stable compact clopen neighbourhood $C$ of $z$ in $U$. The set $(C\cap M)\setminus A$ is compact, so its closure misses $z$. But $z$ is in the closure of $C\cap M$. Thus $z\in\overline A^{\,K}$, proving $Z=F\cap\overline A^{\,K}$ compact.

Finally suppose $U$ is a countable union of compact sets. Choose an increasing exhaustion by stable compact clopens $C_n\subseteq U$. Every member of $\mathcal I$ is contained in some $C_n$. If $S$ is an invariant clopen of $M$ outside $\mathcal I$, choose a nonempty stable compact clopen $B_n\subseteq S\setminus C_n$ for each $n$. Their union $B$ is clopen in $M$ by local finiteness, and meets each $C_n$ in a compact set. Hence $B\in\mathcal I^\perp$ and $B$ is noncompact because it escapes every $C_n$. If $J$ is greatest in $\mathcal I^\perp$ modulo compact sets, applying this argument to $S=M\setminus J$ shows $S\in\mathcal I$. This makes $S$ greatest in $\mathcal I$ modulo compact sets. The reverse implication follows from the quotient criteria. $\square$

In particular, within this family a strict separation requires a gluing open which is not a countable union of compact sets. It cannot occur when $K$ is metrizable. The free-ultrafilter example exhibits exactly this distinction.

## Scope of verification

[SixteenNext.lean](../../LocalPerfectoid/SixteenNext.lean) uses the namespace `ScottishSixteen.Support`. It proves the following statements for ordinary topological spaces and ideals.

| Theorem | Content |
| --- | --- |
| `split_cover`, `lift_iff` | Splitting of compact Hausdorff covers of $K$ and detection of lifts by compact inverse images |
| `compact_preimage_iff`, `classify` | Exact compactness test and classification of the support family |
| `proj_bijective`, `split_locallyCompact`, `supports_proj` | Realization of each $H_J$ by the disjoint union $L_J$ |
| `away_sub_iff`, `realized_iff_top`, `least_iff_orth_top` | Comparison order and the two greatest-member criteria |
| `omitted_ideal`, `omitted_tall`, `strict_separation` | Free ultrafilter example, failure of realization, and existence of the least realized enlargement |

[SixteenNextDescent.lean](../../LocalPerfectoid/SixteenNextDescent.lean) proves the topological descent step in `ScottishSixteen.Descent.proper` and `locally_profinite`. The theorems `ScottishSixteen.Support.diagonal` and `countable_criteria` prove the diagonal argument for countably generated ideals on the discrete natural numbers. The theorem `ScottishSixteen.Descent.boundary_iff` proves the fixed-point boundary criterion for any family of relatively closed subsets satisfying the compact-neighbourhood hypothesis, as the invariant clopens do here. The countable diagonal argument for general invariant clopens is in prose.

The Lean proofs use only `propext`, `Classical.choice` and `Quot.sound`. Constructing the perfectoid gluing, passing from a diamond atlas to a locally profinite equalizer, and interpreting support as descent and a categorical universal property remain mathematical arguments outside Lean. The available literature search located the free-action comment in the book and results on invariant affinoids, including [Caraiani, Gulotta and Johansson, §2.1](https://ems.press/content/serial-article-files/33009). It did not locate the separating example or this pair of criteria. No claim of priority is intended.
