# Problem 16. Finite quotients of diamonds

Lean proves [two quotient tests for general group actions](../../LocalPerfectoid/Questions/Q16/PerfQuotient.lean) on both full sites with the effective atlas convention. It also proves [nonexistence and strict separation for faithful actions](#faithful-actions-of-order-two). The geometric simplifications in §§1–4, including the general comparison between the two sheaf tests, are mathematical arguments for review.

The [change of topology for a single atlas](../Problem16Sites.md) explains where v-descent enters and why comparing the two ambient orbit quotients requires a further argument.

[Hansen's question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_16) asks for criteria for the sheaf quotient and for a categorical quotient in diamonds. Take a diamond $X$ with an action of a finite group $G$. Write $P$ for the quotient in pro-étale sheaves on $\mathrm{Perf}$ and $Q$ for the quotient in v-sheaves. The categorical target category here is all diamonds and all their morphisms.

## Results

1. **Quasi-compact diagonal suffices for both quotients.** If $X$ has quasi-compact diagonal (in particular, if it is separated or quasi-separated), $P=Q$ is a diamond and is the categorical quotient. There is no freeness, tameness, local spatiality or quasi-compactness hypothesis. The same holds on a cover by $G$-stable opens with quasi-compact diagonal.
2. **Exact sheaf criterion.** For arbitrary $X$, $P$ is a diamond if and only if $Q$ is. Section 3 gives an equivalent test entirely in terms of ordinary open subsets and quasi-compact opens in the perfectoid spaces of arrows of $X$ and its $G$-translates on a fixed atlas. It works without any separation hypothesis.
3. **Exact categorical criterion.** Section 4 gives a least-relation test on the same atlas. The collection being tested uses only maps of strictly totally disconnected affinoid perfectoid spaces, pro-étale equivalence relations, and containment of sub-v-sheaves. It does not quantify over categorical quotients or require a universal mapping property to be checked. It is less computationally convenient than the sheaf test.
4. **There can be no categorical quotient.** Section 5 gives an involution of a quasi-compact, non-quasi-separated perfectoid space for which no categorical quotient exists in diamonds. Consequently neither sheaf quotient is a diamond. The obstruction persists over a fixed algebraically closed perfectoid field. In particular this goes beyond a counterexample to representability by perfectoid spaces.

## 1. Charts and a compact gluing lemma

Throughout, [S] denotes Scholze, [*Étale cohomology of diamonds*](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf), especially §§7, 10–11, and the proof of Proposition 14.10. Use the usual smallness convention there. A strictly totally disconnected perfectoid space is abbreviated STD. By [S, 7.19, 7.22], a quasi-compact separated pro-étale map to an STD space $S$ is affinoid pro-étale with STD source $B$. Its underlying map is described by a pro-constructible generalizing embedding
$$
 |B|\ \hookrightarrow\ |S|\times_{\pi_0 S}\pi_0 B.
$$
This description is fully faithful and every such embedding occurs. Here $\pi_0$ is profinite, and each component has a unique rank-one point, generalizing all its points. Each component in $B$ maps to a generalizing chain in a component of $S$. In particular it contains the unique lift on that component of the rank-one point of the base. A closed immersion into an STD space amounts to a closed subset which is a union of components. Indeed such a subset is generalizing and specializing, and the set of components is closed by compactness. We also use that affinoid perfectoid spaces are separated as diamonds, and that a quasi-compact injection of v-sheaves into an STD space is a pro-constructible generalizing subspace by [S, 10.5–10.6].

**Compact gluing lemma.** Let $S,T$ be STD. Suppose finitely many subobjects $B_a\subset S\times T$ are represented by perfectoid spaces and the first projection of each $B_a$ is quasi-compact separated pro-étale. Then their sheaf union is represented by an affinoid pro-étale space over $S$, the same in the pro-étale and v-topologies. The same assertion applies to the second projection if it satisfies the analogous hypothesis.

*Proof.* Put $D_a=\pi_0 B_a$. The fiber product $B_a\times_S B_b$ is affinoid pro-étale over $S$. Its components are indexed by $D_a\times_{\pi_0 S}D_b$. Indeed over a pair of components one intersects their generalizing chains in the same base component, always retaining the rank-one point. Equality of the two maps into $T$ cuts out the closed immersion
$$
 C_{ab}=B_a\times_{S\times T} B_b\ \hookrightarrow\ B_a\times_S B_b.
$$
Thus it selects a closed set of components. These closed sets give an equivalence relation on $\coprod_a D_a$. To see transitivity, work at the rank-one point of the common base component. The two lifts agree there as maps into $T$, which suffices on the whole common chain since the equalizer is closed. There is no identification within a single $D_a$, by the subobject hypothesis.

The quotient $D$ is compact Hausdorff by closedness of the equivalence relation. It is profinite. Indeed it has a finite closed cover by the homeomorphic images of the $D_a$. Here is an elementary proof of the zero-dimensionality assertion. To separate two distinct points start with a function taking the values 0 and 1 on those two points. Extend it successively over the finitely many closed profinite pieces. A continuous $\{0,1\}$-valued function on a closed subset of a profinite space extends by separating the two compact fibers by a clopen set. The finite closed pasting lemma at each step proves continuity.

In $|S|\times_{\pi_0 S}D$ take the union of the images of $|B_a|$. Each image is pro-constructible by compactness for the constructible topology and generalizing by the chain description. The finite union thus defines an affinoid pro-étale $E\to S$ by [S, 7.22]. Equivalently construct the profinite base change by $D$ first and use [S, 7.6] for its pro-constructible generalizing subset. The maps $B_a\to E$ are pro-étale by the same description. They constitute a finite quasi-compact jointly surjective cover. Their pairwise fiber products over $E$ are precisely $C_{ab}$, by construction on components and on their chains. Hence the map from $E$ into $S\times T$ obtained by descent is a monomorphism, with image the indicated union in either topology. $\square$

**Atlas convention.** Choose an atlas $a:W=\coprod_i W_i\to X$ which is a surjective quasi-pro-étale map in the pro-étale topology. Take each $W_i$ STD with split pro-étale covers. One may take strictly w-local perfectoids with extremally disconnected component spaces, as in [S, proof of 14.10]. For clarity, an alternative construction of a splitting cover of an STD space $S$ follows. Let $D=\beta(|S|_{\rm disc})$ be the Stone–Čech compactification of its underlying discrete set and $b:D\to |S|_{\rm cons}$ the extension of the identity to the constructible topology. In the profinite base change $|S|\times_{\pi_0 S}D$ take the subset
$$
 \{(s,d):s\text{ is a generalization of }b(d)\}.
$$
This is pro-constructible since the order relation is closed in the constructible topology, as seen by testing quasi-compact opens, and is generalizing. It defines a surjective affinoid pro-étale $W_S\to S$. Each component has closed point $(b(d),d)$, varying continuously for the constructible topology. A pro-étale cover of $W_S$ can be refined to a finite jointly surjective family of affinoid pro-étale spaces. Pulling their disjoint union back topologically to these closed points in the constructible topology gives a profinite surjection onto $D$, which splits by projectivity of $D$. The resulting choice of components of the cover lifts each whole chain since the chosen component contains its closed point. By [S, 7.22] this is a section of the cover. These splitting atlases exist by starting with an STD atlas and refining in this way. For a quasi-separated $X$, the sufficiency argument below also works with any STD atlas.

## 2. The sheaf quotient and the atlas

For $g\in G$ put
$$
 B_{ij,g}=\{(s,t)\in W_i\times W_j:\ a(t)=g\,a(s)\}.
$$
These are fiber products over $X$. They are represented by perfectoid spaces pro-étale over both $W_i,W_j$, since these are STD and the atlas is quasi-pro-étale. Both projections are separated, since a graph into the other STD factor gives a monomorphism into the product and that factor is separated. Let $H_{ij}\subset W_i\times W_j$ be their sheaf union.

This union agrees in the pro-étale and v-topologies *even before* we know whether the quotient is a diamond. Indeed each $B_{ij,g}$ has an affinoid open cover by pieces as in the compact gluing lemma. For any test affinoid perfectoid space mapping to the v-union, a v-cover lifts it into the disjoint union of the $B_{ij,g}$. By quasi-compactness one can take finitely many quasi-compact pieces of this cover and then finitely many affinoid opens of the $B_{ij,g}$ containing their images. Their finite union in the lemma is a sub-v-sheaf of the product and contains the original map by descent. It is a pro-étale union as well. This proves the claim.

Thus $H=\coprod_{i,j}H_{ij}$ is both $W\times_P W$ and $W\times_Q W$. For either sheaf topology this follows by computing the kernel pair of the effective orbit equivalence relation. The maps $W\to P$ and $W\to Q$ are epimorphisms for their respective topologies.

**Atlas lemma.** The following conditions are equivalent.

* $P$ is a diamond.
* $Q$ is a diamond.
* Every $H_{ij}$ is represented by a perfectoid space pro-étale over $W_i$ and $W_j$.

They imply $P=Q$, and this sheaf represents the categorical quotient.

*Proof.* The third condition directly presents $P$ as a diamond. A diamond is a v-sheaf [S, 11.9], so if $P$ is a diamond then $P=Q$ by v-sheafification. Suppose now that $Q$ is a diamond.

For any $z=\operatorname{Spa}(C,\mathcal O_C)\to Q$ with $C$ algebraically closed, $X_z\to z$ is finite étale. After a v-cover by an extension $z'=\operatorname{Spa}(C',\mathcal O_{C'})\to z$ of such points it has a section. To get this section use the v-epimorphism $X\to Q$ followed by a rank-one geometric point of a nonempty member of the cover. The translates of that section exhibit $X_{z'}$ as the finite constant space on its orbit. They cover by the definition of the orbit sheaf. Distinct translates cannot coincide on any nonempty test space over $z'$, since such a space v-covers the single point $z'$ and $X$ is a v-sheaf. Finite étaleness descends by [S, 10.11(iii)]. In particular $X_z$ is a finite disjoint union of copies of $z$.

Lift $W_i\to Q$ into an STD atlas of $Q$, using the splitting property. The lift lands in a finite union $U$ of its STD summands, itself STD. We claim that $W_i\to U$ is pro-étale. This map is quasi-compact separated. For a rank-one point $z\to U$, the fiber $W_i\times_Q z$ is pro-étale over $z$, by pulling the quasi-pro-étale chart $W_i\to X$ back to the finite constant $X_z$. The subspace $W_i\times_U z$ is obtained from it by requiring the two lifts to $U$ to agree. This is a closed immersion, since $U$ is separated, and hence quasi-pro-étale by [S, 10.6]. The resulting map to $z$ is pro-étale, since $z$ is STD, and it is quasi-compact separated. It is therefore a profinite set times $z$ by [S, 7.22]. Now [S, 7.19] proves the claim. Consequently $W_i\to Q$ is quasi-pro-étale and $W_i\times_Q W_j=H_{ij}$ is pro-étale over both factors. This finishes the proof. $\square$


## 3. An open-set test, and all diamonds with quasi-compact diagonal

Fix $i,j$, abbreviate $B_g=B_{ij,g}$, and set $Z=W_i\times W_j$. For a finite list $C_a\subset B_{g_a}$ of quasi-compact opens, form, for each $h\in G$, the ordinary subset
$$
 E_h=\bigcup_a \operatorname{im}\bigl(|B_h\times_Z C_a|\longrightarrow |B_h|\bigr).
$$
Fiber products here are essential. Equality of underlying points in a set-theoretic product would forget information on field maps.

**Open-set criterion.** For all $i,j$, all $g\in G$, and every $r\in |B_{ij,g}|$, require a finite list as above such that $r\in E_g$ and every $E_h$ is open in $|B_h|$. This is necessary and sufficient for the sheaf quotient to be a diamond.

*Proof.* For a list write $E\subset Z$ for the union of its $C_a$. By the compact gluing lemma it is affinoid pro-étale over each STD factor. To see the applicability of that lemma to a quasi-compact open of $B_g$, observe that its projections are quasi-compact and separated and use [S, 7.19]. The inverse image of $E$ in $B_h$ has underlying set $E_h$, by the cover by the $C_a$. It is a quasi-compact injection there. Indeed on any affinoid chart of $B_h$, take the product over $W_i$ with $E$ and impose equality in the separated space $W_j$. By [S, 10.6] it is the pro-constructible generalizing subspace of that chart, and hence it is an open immersion if $E_h$ is open.

If the criterion holds, these $E$ cover $H_{ij}$ as sheaves, since after pullback to each $B_h$ they cover by ordinary opens. For two such $E,E'$, their intersection is open in $E'$. Indeed its inverse images in the finite set of quasi-compact pieces defining $E'$ are open by the preceding paragraph. This cover of $E'$ is a v-cover, so openness descends by [S, 10.11(i)]. Thus $H_{ij}$ is obtained by gluing perfectoid spaces along open immersions and is pro-étale over each factor. Apply the atlas lemma.

Conversely if $H_{ij}$ has this representation, cover it by quasi-compact opens. The inverse image of any one of these in each $B_h$ is open. The $B_h$ together cover $H_{ij}$ as pro-étale sheaves, so finitely many quasi-compact opens in these inverse images already cover the given quasi-compact open as a sheaf. This follows by lifting its identity locally and taking a finite quasi-compact refinement of that cover. Its inverse images are now exactly the $E_h$ associated to that finite list. $\square$

**Corollary.** If $\Delta_X:X\to X\times X$ is quasi-compact then the criterion holds. In fact, choose a quasi-compact open $O\subset W_i\times W_j$ about the image of $r$. The product here is represented by a perfectoid space, as in the proof of [S, 11.4]. No quasi-compactness of the whole absolute product is needed. For each $g$, $C_g=B_g\times_Z O$ is a quasi-compact open of $B_g$ because $B_g\to Z$ is a base change of the quasi-compact diagonal of $X$. Use these finitely many $C_g$. Then $E_h$ is precisely the inverse image of $|O|$, so is open.

This includes all separated diamonds since their diagonal is a closed immersion, as well as all quasi-separated diamonds. For the latter claim, for any affinoid perfectoid $A$ and pair of maps $A\rightrightarrows X$, the equalizer is the closed subspace of the quasi-compact $A\times_X A$ obtained by imposing equality in $A$. Thus the equality locus is quasi-compact. The distinction matters because quasi-separatedness of $X$ as an object can be stronger than quasi-compactness of $\Delta_X$ [S, Remark 10.8].

If $X$ has a cover by $G$-invariant open subdiamonds with quasi-compact diagonal the same conclusion follows. Take the atlas on the members of the cover. For a given arrow $r$, shrink its two original chart neighborhoods to map into one such invariant open, and carry out the preceding construction there, shrinking $O$ correspondingly. Equivalently the quotients of the invariant opens glue along the open quotients of their intersections.

## 4. A test for the categorical quotient

There is a distinction between being able to represent orbit classes and being able to map universally to diamonds. The following gives a necessary and sufficient criterion for the latter with no assumptions on $X$. Its data are systems of perfectoid spaces. One can use the open-set test first, since whenever it succeeds no additional test is needed.

On $W=\coprod_iW_i$ of §2 make the following collection $\mathcal K$ of relations.

* Choose, for each $i$, a surjective map $u_i:W_i\to S_i$ of STD spaces. It need not be pro-étale. Write $S=\coprod_i S_i$.
* On $S$ choose a pro-étale equivalence relation $L\subset S\times S$. Concretely choose subobjects $L_{ij}\subset S_i\times S_j$ represented by perfectoid spaces pro-étale over both factors, containing the identities and closed under interchange of factors and composition.
* Retain these data precisely when for every $i,j,g$ the map $B_{ij,g}\to S_i\times S_j$ induced by $u_i,u_j$ factors through $L_{ij}$. Record the relation
  $$
  K_{ij}=(u_i\times u_j)^{-1}L_{ij}\subset W_i\times W_j.
  $$
  The $K=(K_{ij})$ so obtained comprise $\mathcal K$.

Here containment and intersection are interpreted on test spaces as sub-v-sheaves. One may work with a set of possibilities: subobjects of a fixed sheaf form a set on a fixed small site. A surjection of STD spaces is a v-cover, so up to unique isomorphism over the source it is determined by its kernel pair. The possible $L_{ij}$ are again subobjects.

**Least-relation criterion.** A categorical quotient in diamonds exists if and only if $\mathcal K$ is nonempty and
$$
 K_{\min}=\bigcap_{K\in\mathcal K}K\quad\text{belongs to }\mathcal K.
$$
Equivalently the set of the indicated compatible relations has a least member under inclusion. When the test succeeds the answer is $S/L$ for any data giving the least member. Equivalently it is the v-quotient $W/K_{\min}$. In particular a categorical quotient, if it exists, is a v-epimorphic image of $X$. The criterion involves intersections, pullbacks, membership in pro-étale relations, and ordinary maps between perfectoid spaces. It can be used negatively by exhibiting a family of incompatible upper bounds on any putative least relation, as in §5.

*Proof.* Every retained choice yields an invariant morphism $f:X\to S/L$. Indeed the condition for $g=1$ gives descent along $W\to X$, and the remaining conditions give invariance. The target is a diamond by definition. The map on $W$ is a v-epimorphism with kernel pair $K$, since $W\to S$ is a v-cover and $S\to S/L$ is a pro-étale sheaf epimorphism.

Conversely, consider **any** invariant map $f:X\to Y$ into a diamond. Its kernel relation pulled back to $W$ belongs to $\mathcal K$. Choose a surjective quasi-pro-étale atlas $U\to Y$ with $U$ a disjoint union of STD spaces. Each $W_i\to Y$ lifts to $U$, since its pullback is a pro-étale cover of $W_i$. A lift lands in a finite union $U_i$ of STD summands. Its image in $U_i$ is pro-constructible and generalizing by [S, 10.5, proof]. Hence it gives an STD subspace $S_i$ affinoid pro-étale over $U_i$ and a surjective map $u_i:W_i\to S_i$. The composite $S_i\to Y$ is quasi-pro-étale. Therefore $L_{ij}=S_i\times_Y S_j$ is represented by a perfectoid space pro-étale over both factors. These data meet the required conditions by invariance, and pull back to exactly the kernel of $W\to Y$.

If a categorical quotient exists, its kernel on $W$ therefore lies in $\mathcal K$ and is contained in every member by the factorization property. Conversely, if the least member exists, take the associated invariant morphism $f:X\to S/L$. Every invariant map out of $X$ has kernel on $W$ containing $K_{\min}$. It thus descends uniquely along the v-epimorphism $W\to S/L$, since diamonds are v-sheaves. This is the categorical quotient. $\square$

There is another way to implement the test after computing the intersection. Look for surjections $u_i$ of STD spaces as above with kernel contained in $K_{\min}$. Compute the v-image of $K_{\min}$ in $S\times S$. The only additional check is whether on each $S_i\times S_j$ it is represented by a perfectoid space pro-étale over both factors. Indeed the image is automatically an equivalence relation and pulls back to $K_{\min}$, by effective descent of relations along the v-cover $W\to S$. When the possible maps separate all orbit classes on tests, so that $K_{\min}=H$, categorical existence reduces exactly to §3.


## 5. An involution without a categorical quotient

Let $C$ be an algebraically closed perfectoid field of characteristic $p$, and $D=\operatorname{Spa}(C,\mathcal O_C)$. In this section, when $A$ is profinite we write the same letter for the perfectoid $D\times\underline A$ if the meaning is clear. This is just the affinoid pro-étale space over $D$ attached to $A$. Maps of profinite sets induce pro-étale maps, and finite fiber products over $D$ in this construction are computed on profinite sets. For disjoint unions of profinite sets we take the corresponding disjoint union of perfectoids.

For every positive integer $n$, let $P_n$ be the one-point compactification of the countable discrete set of points $(m,\pm)$, $m\ge1$. Denote its limit point by $a_n$. Let $\tau_n$ exchange the two signs for each $m$ and fix $a_n$. Let $A$ be the one-point compactification of the disjoint union $\coprod_n P_n$, with new point $\infty$. All these compacta are profinite. Put $B=A\setminus\{\infty\}$ and $\tau|_{P_n}=\tau_n$, so $\tau$ is an involution on $B$ extending continuously by fixing $\infty$.

Glue two copies $A_0,A_1$ of the affinoid perfectoid $A$ along the open subspace $B$ by $\tau$. Call the resulting perfectoid space $X$. It is quasi-compact, and the intersection of its two quasi-compact opens $A_0,A_1$ is not quasi-compact. Swapping the copies by the identity on their coordinates defines an involution $\sigma$ on $X$, since $\tau^2=1$. An invariant map out of $X$ is exactly a map out of $A$ which agrees with its $\tau_n$-translate on each $P_n$.

**A family of test diamonds.** For every sequence $\mathbf k=(k_n)_{n\ge1}$ of positive integers put
$$
 F_n=\{a_n\}\cup\{(m,\pm)\in P_n:m\ge k_n\},\qquad
 B_{\mathbf k}=\{\infty\}\cup\coprod_nF_n.
$$
The $F_n$ are clopen in $P_n$ and $B_{\mathbf k}$ is closed in $A$. Use the continuous extension of $\tau$ in the following formula. Consider the relation on $A$ whose topological space of arrows is the disjoint union
$$
 E_{\mathbf k}
 =\bigl(\Delta A\ \cup\ \operatorname{graph}(\tau|_{B_{\mathbf k}})\bigr)
 \ \amalg\ \coprod_n\operatorname{graph}(\tau_n|_{P_n\setminus F_n}).
$$
The first summand is given its compact subspace topology in $A\times A$. The remaining summands are finite discrete spaces. This distinction in topologies is important.

The two projections are pro-étale. The arrow map is a monomorphism into $A\times_D A$ and hence into $A\times A$ in sheaves. For example on each pair of summands, equality of images is computed by the fiber product of the corresponding profinite sets over the profinite set $A\times A$, so no extra pairs are identified. This is an equivalence relation in sheaves. The compact summand alone is the relation generated by the restricted involution on its closed invariant domain, and its multiplication and inversion are continuous for the compact topology. Products involving any one fixed discrete summand have both endpoints among finitely many isolated points, so their multiplication is also continuous. This checks the structure maps on the disjoint union. Thus $Y_{\mathbf k}=A/E_{\mathbf k}$ is a diamond, with kernel pair exactly $E_{\mathbf k}$. The maps $A\to Y_{\mathbf k}$ are invariant on each $P_n$, hence give invariant maps $X\to Y_{\mathbf k}$.

**Obstruction.** Suppose a categorical quotient $q:X\to Y$ in diamonds exists. The invariant projection $X\to D$ induces a structure map $Y\to D$. The induced maps $Y\to Y_{\mathbf k}$ are over $D$, by uniqueness. Write $f:A\to Y$ for the restriction to the first copy. Choose a quasi-pro-étale atlas $U\to Y$ with STD summands. Pulling back to $A$ and taking a finite quasi-compact refinement yields a surjective pro-étale $V\to A$ lifting to $U$ with $V$ a finite disjoint union of affinoid pro-étale spaces over $A$. In particular $V$ comes from a profinite set over $D$. Write $v:|V|\to A$ for its continuous surjection on points.

The sheaf
$$
 L=V\times_Y V
 = (V\times_D V)\times_{U\times_D U}(U\times_Y U)
$$
is represented by a perfectoid space. This is the key use of the hypothesis that $Y$ is a diamond. The rightmost term is perfectoid by the STD atlas property, and fiber products of perfectoids over perfectoids exist. The map to $V\times_D V$ is a monomorphism. No quasi-compactness assumption on $Y$ or on its diagonal is made.

The image of $|V\times_A V|$ in $|L|$ is quasi-compact. Cover this image by finitely many affinoid opens of $L$, and let their union be $N$. For each $n$ the compact profinite set
$$
 T_n=\{(b,c)\in |V|^2:v(b)\in P_n,\ v(c)=\tau_n(v(b))\}
$$
maps continuously into $|L|$ by invariance of $f$. Indeed it is the perfectoid pullback of the graph on $P_n$, so this map follows from equality of the two maps to $Y$. All members over $a_n$ map into $N$, since their images in $A$ agree. The complement of the inverse image of $N$ in $T_n$ is compact and projects to a closed subset of $P_n$ avoiding $a_n$. The projection $T_n\to P_n$ is surjective. Thus for each $n$ there is a pair in $T_n$ mapping into $N$ with coordinates in $A$ equal to $(m_n,+)$ and $(m_n,-)$ for some finite $m_n$.

Choose $k_n=m_n+1$. The comparison $Y\to Y_{\mathbf k}$ induces a map
$$
 L\longrightarrow A\times_{Y_{\mathbf k}}A=E_{\mathbf k}.
$$
The image of the quasi-compact set $N$ meets the discrete summand indexed by $n$ for every $n$. This is impossible since the summands form a disjoint open cover of $E_{\mathbf k}$. Hence no such categorical quotient exists. The same argument applies in diamonds over $D$. $\square$

In this example the underlying pointwise orbit relation on $A$ is even the orbit relation of a global continuous involution of a profinite set. Simply taking that profinite orbit space would miss the universal mapping obstruction. The topology on the space of arrows records precisely the extra issue.

## Lean verification of the obstruction

[SixteenMain.lean](../../LocalPerfectoid/Questions/Q16/SixteenMain.lean) proves the compactness argument as `ScottishSixteen.no_common_comparison`. It allows every compact cover of $A$, every locally compact arrow space and continuous lifts of the diagonal and the separate rows agreeing at the fixed points in the sense used above. The conclusion rules out compatible comparisons to the test spaces for all choices of $\mathbf k$. The companion theorem `ScottishSixteen.kernel_obstruction` allows any locally compact topology on the pulled-back kernel of an invariant map. In the geometric application, the map of sets in that version is evaluated on $D$-points, so it lands in $Y(D)$.

* [SixteenSpace.lean](../../LocalPerfectoid/Questions/Q16/SixteenSpace.lean) constructs the two profinite spaces and the involution on the coordinates.
* [SixteenGluing.lean](../../LocalPerfectoid/Questions/Q16/SixteenGluing.lean) realizes the gluing as a topological quotient and proves the compactness, failure of quasi-separatedness and the involution properties.
* [SixteenArrow.lean](../../LocalPerfectoid/Questions/Q16/SixteenArrow.lean) realizes $E_{\mathbf k}$ as a closed subspace of $(A\times A)\times\mathbf N$ using coordinate 0 on the compact summand and $n+1$ on the exceptional summand of row $n$. It proves the continuity of the structure maps and of the maps from each row.

The Lean proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. The passage from diamonds to the topological obstruction still uses [S], in particular the correspondence between profinite sets and affinoid pro-étale spaces over $D$, existence of atlases, and effectiveness of pro-étale equivalence relations. The alternative construction below proves categorical nonexistence in Lean using effective atlases.

## The ambient coequalizer in Lean

Use the category of characteristic-$p$ affinoid perfectoid pairs, with all morphisms between their adic spaces. For an adic space take the associated sheaf of its presheaf of maps from these tests. A sieve covers if after every base change to a test it contains a finite jointly surjective family. [AffFibres.lean](../../LocalPerfectoid/Questions/Q16/AffFibres.lean) proves that it suffices to test the original sieve. The completed tensor product over the common affinoid is perfect by continuity of inverse Frobenius and the adic fibre product lifts every compatible pair of points.

Let $K=\beta\mathbf N$, $K^*=K\setminus\mathbf N$ and $P_S=K^*\cup S$. In the sheaf associated to the profinite chart for $K$, take the subsheaf generated by the maps from $P_S$ for $S\in I$. Glue two copies of the chart sheaf along this subsheaf. On the probe $P_U$ the two maps agree exactly when $U\in I$. For the converse direction, local factorization gives a finite jointly surjective family. Its images at principal points place $U$ inside a finite union of members of $I$. This is [v_kernel](../../LocalPerfectoid/Questions/Q16/PerfectoidSite.lean).

To identify this gluing with the quotient, one needs descent for the two closed sheets of the profinite double along $K^*$. A map landing in a closed profinite subspace factors through its chart by bounded extension of continuous functions and clopen idempotents. Intersecting the supports of the points over a closed subset gives a perfectoid quotient realizing its inverse image. Thus the two closed sheets give a v-cover. [OpenPush.lean](../../LocalPerfectoid/Questions/Q16/OpenPush.lean) handles the gluing along opens of the original adic space. The two universal properties and the overlap equations prove [v_quotient](../../LocalPerfectoid/Questions/Q16/Ambient.lean) for every target v-sheaf. This computes the ambient quotient. The next argument verifies the target tests using closed probes.

## Diamond atlases and two quotient criteria in Lean

The Lean theorems here concern the twisted involution on the perfectoid double associated to an ideal $I$ of subsets of $\mathbf N$ containing the finite sets. The base field may be any perfectoid field of characteristic $p$. All morphisms between tests are allowed, without requiring them to preserve the base field. Write $K=\beta\mathbf N$, $K^*=K\setminus\mathbf N$, $P_S=K^*\cup S$, and
$$
 H_J=\{S\subseteq\mathbf N : S\cap J\text{ is finite}\},
 \qquad I^\perp=\{J:I\subseteq H_J\}.
$$
A greatest member modulo finite sets of $I$ is some $T\in I$ such that $S\setminus T$ is finite for every $S\in I$. This is equivalent to $I=H_{T^c}$ for some $T$.

Recall the action. Form the profinite double of $K$ with the two copies identified over $K^*$. Glue two copies of this double along the inverse image of $\bigcup_{S\in I}\overline S$, using the swap of the two inner sheets. The involution interchanges the two outer copies by the identity on double coordinates. The gluing is quasi-compact, and is non-quasi-separated for proper $I$. The two charts are actual perfectoid adic spaces. The proof of `action_pro` uses the open immersions, pullback and pushout for this gluing to give a perfectoid atlas of its associated v-sheaf.

The following results are in `ScottishSixteen.Support.Perf`.

| Result for this family | Lean theorem |
| --- | --- |
| The v-sheaf quotient is a diamond exactly when $I$ has a greatest member modulo finite sets | `diamond_criteria`, first conjunct |
| The coequalizer in diamonds exists exactly when $I^\perp$ has a greatest member modulo finite sets | `hasCoequalizer_iff` |
| A nonidentity involution can have no coequalizer in diamonds | `involution_no_coequalizer` |
| An affinoid perfectoid categorical quotient can exist even though the v-sheaf quotient is not a diamond | `separate_diamond_quotient` |

### Definitions and comparison with the two sites

[Diamonds.lean](../../LocalPerfectoid/Questions/Q16/Diamonds.lean) uses the effective atlas description on the affinoid perfectoid v-site. Each object of the atlas is an affinoid perfectoid space, and maps into the target from affinoid tests lift locally for finite jointly surjective families. The relation of every two atlas charts is represented on all such tests by an adic space with pro-étale projections. The condition `ProEtale` uses open affinoid perfectoid neighbourhoods in source and target and small cofiltered limits in the category of affinoid perfectoids. Étaleness at each stage is Tau Ceti's `AdicSpace.IsEtaleLocalDescription`. The two projections can use different presentations. Limits can be tested on affinoids since maps from general perfectoid spaces glue over affinoid opens. This is the affinoid basis form of [Scholze, Definition 7.8](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf#page=32).

For the Lean definition `Diamond`, [Effective.lean](../../LocalPerfectoid/Questions/Q16/Effective.lean) proves that the family is effective epimorphic in the actual sheaf category. It proves descent on a test by choosing local lifts and applying the sheaf axiom. Uniqueness makes the descended sections natural in the test. [RelationPullback.lean](../../LocalPerfectoid/Questions/Q16/RelationPullback.lean) identifies each relation square with a pullback in this category using left exactness of sheafification. No subcanonicity axiom is used. [Coequalizer.lean](../../LocalPerfectoid/Questions/Q16/Coequalizer.lean) forms the full subcategory and proves the categorical test for Mathlib's `HasCoequalizer`.

Here is the mathematical comparison with the usual definition on all perfectoid spaces. We use the usual smallness convention and restriction to the affinoid basis. Starting from a diamond in [Scholze, Definitions 11.1–11.2](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf#page=54), refine the presenting space by its affinoid opens. Proposition 11.3 identifies the kernel relation and shows that the refinement again presents the same diamond. Proposition 11.9 gives the v-sheaf property. The covering and pairwise presentation conditions above follow. Conversely take the disjoint union of the affinoids in a v-atlas and the disjoint union of its pairwise representing spaces. By subcanonicity these give a representable equivalence relation with pro-étale projections. Its pro-étale sheaf quotient is a diamond and hence already a v-sheaf by [Proposition 11.9](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf#page=56). It is therefore the v-sheaf quotient of the same relation, which is the original target by effective descent. This comparison of the two topoi is a mathematical argument using the cited results, beyond the Lean theorem on the affinoid v-site.

### The obstruction for arbitrary targets

The negative direction needs only an atlas whose pairwise relations have open affinoid perfectoid charts. In particular there is no assumption that these relations are quasi-compact. Consider two sections of such a target on $K$ agreeing on all $P_S$ with $S$ finite. Let $H$ consist of the $S$ for which they agree on $P_S$. The proof of [Atlas.top](../../LocalPerfectoid/Questions/Q16/Atlas.lean) shows directly that $H$ has a greatest member modulo finite sets.

Lift the pair jointly over a finite v-cover by tests $X\to K$. On a fixed test each open affinoid chart of the relation defines a locus in $|X|$ where both lifts can be realized by that chart after further base change. This locus commutes with base change by the compatible-point lifting property for the completed tensor product. It is exactly the image of one affinoid perfectoid test. Impose the first equality using a fibre product and the second using the quotient by the intersection of supports where the pulled-back functions agree. The principal points of its image in $K$ constitute a member of $H$, by adjoining the remainder and descending over a finite v-cover.

Above $K^*$ these loci pull back to an open cover of a compact test, so choose finitely many there. For each $S\in H$ use the test over $P_S$. The same selected loci pull back to opens, and the complement of their union is compact with image contained in the discrete set of principal points. Its image is finite. Thus the principal supports of the selected charts dominate $S$ modulo finitely many points in the image of $X$. Taking the finite union over the original cover gives a member of $H$ dominating every $S\in H$. This avoids any choice of a splitting atlas.

### The positive models

For $H_J$ the cross relation on the two copies of $K$ is
$$
 L_J=P_{J^c}\amalg\coprod_{n\in J}\{n\}.
$$
[Representing.lean](../../LocalPerfectoid/Questions/Q16/Representing.lean) realizes this as an open subspace of the chart of $P_{J^c}\amalg K$. Every map into it from an affinoid test lands in a finite block $P_{J^c}\amalg (A\cap J)$ for some finite $A$. That block projects as the inclusion $P_{J^c\cup A}\to K$. Conversely, agreement on a test implies the base maps agree, by the common retraction and faithfulness on affinoids. The principal support meets $J$ finitely. This gives a unique lift to a finite block and hence to $L_J$.

[ProProbe.lean](../../LocalPerfectoid/Questions/Q16/ProProbe.lean) presents each $P_S\to K$ as a cofiltered limit of actual clopen immersions. At a finite set $d$ delete the principal points of $d\setminus S$. A compatible cone lands in every such neighbourhood and so factors uniquely through the closed chart, by the analytic closed factorization theorem. Both projections of the relation are thus pro-étale. Diagonal and source charts also have pro-étale presentations. [ProCriteria.lean](../../LocalPerfectoid/Questions/Q16/ProCriteria.lean) proves the two criteria simultaneously for any target class containing these pro-étale presentations and admitting the open relation chart test above. This broader theorem isolates exactly what is needed from diamond theory.

### The pro-étale sheaf quotient

[ProAmbient.lean](../../LocalPerfectoid/Questions/Q16/ProAmbient.lean) computes the quotient directly in sheaves on the affinoid perfectoid pro-étale site. The two closed sheets of the double have complements consisting of isolated points. They are limits of the clopen immersions deleting finite subsets of those complements, by the closed factorization argument. Likewise $P_S$ is covered by $K^*$ and $\overline S$ using pro-étale maps.

[Original.lean](../../LocalPerfectoid/Questions/Q16/Original.lean) compares the pro-étale and v-sheafifications of the same presheaf pushout. On a pair of arrows to the two presenting charts the equality tests coincide. Any two pro-étale sections can locally be lifted to such charts. Thus the map to v-sheafification is injective on every affinoid test. The image of a pro-étale atlas covers after changing topology and the injection preserves its kernel, giving necessity by the v-site criterion. Conversely the two presenting charts already form an effective epimorphic family on the pro-étale site. The same relation presentations work when $I$ has a greatest element modulo finite sets. This argument compares the particular quotients without assuming a general equivalence of the two definitions of diamonds.

### The categorical obstruction on the pro-étale site

[ProSource.lean](../../LocalPerfectoid/Questions/Q16/ProSource.lean) exhibits the original twisted space as a diamond on the affinoid perfectoid pro-étale site. Here the atlas in [ProAtlas.lean](../../LocalPerfectoid/Questions/Q16/ProAtlas.lean) is effective epimorphic in the sheaf category, with pairwise kernel relations represented on affinoid tests by perfectoid spaces with pro-étale projections. The argument uses no assumption that a target with such an atlas is a v-sheaf.

Suppose the action admits a categorical coequalizer. The ambient sheaf quotient then has a universal arrow to a diamond $Y$. For every $J\in I^\perp$ the explicit model for $H_J$ is a pro-étale diamond, so the canonical map into it factors through $Y$. Whenever the two maps to $Y$ agree after an affinoid test $W\to K$, comparison to that model gives agreement in its associated v-sheaf. Thus the principal points of the image of $W$ meet $J$ in a finite set. Since $J$ was arbitrary, this support belongs to $I^{\perp\perp}$.

[ProBound.lean](../../LocalPerfectoid/Questions/Q16/ProBound.lean) applies the finite selection of relation charts above the remainder to this bound. Local lifts to the atlas exist by effectivity. Every covering sieve has a finite jointly surjective refinement since the topology is coarser than the v-topology. The resulting finite union $T\in I^{\perp\perp}$ dominates every $S\in I$ modulo finite sets. Its complement is therefore a greatest member of $I^\perp$ modulo finite sets.

[ProObstruction.lean](../../LocalPerfectoid/Questions/Q16/ProObstruction.lean) proves this necessity for Mathlib's HasCoequalizer in the full subcategory of pro-étale diamonds. Whenever $I$ has a greatest member modulo finite sets, the ambient coequalizer already supplies the categorical one. For countably generated ideals the diagonal argument equates the two greatest-member conditions, giving an equivalence. In particular the bounded-rows involution has no coequalizer in this category.

### Extension through the double orthogonal on the pro-étale site

There is a direct converse on the pro-étale site. Its key assertion is stronger than the implication for greatest members. For a pro-étale diamond $Y$, any two maps from $K$ agreeing on the probes $P_S$ for $S\in I$ also agree on every $P_T$ for $T\in I^{\perp\perp}$. Here and below we use the perfectoid charts associated to the indicated profinite sets.

Consider an affinoid perfectoid test $X\to P_T$. Write $X_S$ for the inverse image of $P_S$. [Slice.lean](../../LocalPerfectoid/Questions/Q16/Slice.lean) realizes it using the quotient of the ring of $X$ by the intersection of supports on that closed subset. This gives a closed embedding on adic points and a surjection on rings. Every point of $X$ belongs to some $X_S$ with $S\in I$, since finite sets belong to $I$.

Two observations let us pass from the closed restrictions to $X$.

* Suppose $D\subset|X|$ pulls back to an open subset on each $X_S$ with $S\in I$. Above a principal point use the open fibre directly. At a point in $D$ over the remainder choose a quasi-compact open neighbourhood $V$ whose part over the remainder lies in $D$. The principal image $E$ of $V\setminus D$ is contained in $T$. Its intersection with every $S\in I$ is finite by compactness on $X_S$, since there the image lies in a discrete set. Therefore $E\in I^\perp$ and $E\subset T$ imply that $E$ is finite. Removing these finitely many fibres proves openness at the chosen point.
* A compatible family of ring sections on these restrictions interpolates to a unique global section. In [Interpolation.lean](../../LocalPerfectoid/Questions/Q16/Interpolation.lean) agreement is tested modulo the valuation supports. Lift the section on the remainder to $a$, and the sections for singleton probes to $b_n$. For the idempotent $e_n$ cutting out the fibre over $n$, form $d_n=e_n(b_n-a)$. Given a power $\pi^m$ of a pseudo-uniformizer of $X$, let $B$ consist of the indices with $d_n\notin\pi^m\mathcal O^+(X)$. For any $S\in I$ a lift $c$ from $X_S$ satisfies $c=a$ on the remainder. The locus $|c-a|\le|\pi^m|$ is open and contains the remainder, so its complement on $X_S$ has finite principal image. This image contains $B\cap S$ by comparison modulo supports. Thus $B$ belongs to $I^\perp$ and is contained in $T$, making it finite. Uniformity and completeness now give convergence of $a+\sum_n d_n$. The resulting section has the prescribed values by closedness of all supports, and uniqueness follows from perfectoid reducedness and detection by analytic valuations.

Lift the two sections locally to atlas charts and apply these observations to their represented kernel relation. Each open affinoid chart of that relation gives an open locus on every closed restriction, hence an open locus on $X$. These loci cover. After restricting $X$ to such a locus the local relation lifts land in a common affinoid chart. [Extend.lean](../../LocalPerfectoid/Questions/Q16/Extend.lean) checks compatibility of the ring sections by lifting a pair of points over the same base point to the completed tensor product, then using uniqueness in the kernel relation. Interpolation yields a ring map. It preserves integral elements by the valuation criterion, and is continuous because it is a map over a common Tate chart. Thus the relation holds on this open cover. Sheaf separation proves the assertion, formalized as [Etale.saturated](../../LocalPerfectoid/Questions/Q16/Saturation.lean).

If $J$ is a greatest member of $I^\perp$ modulo finite sets, then $I^{\perp\perp}=H_J$. The model glued along $H_J$ is a diamond. The extension assertion makes it universal for maps from the ambient quotient to any diamond. [ProCriterion.lean](../../LocalPerfectoid/Questions/Q16/ProCriterion.lean) combines the two directions for Mathlib's coequalizer and proves both criteria for the same involution on both sites. It also gives the free-ultrafilter separation on the pro-étale site.

### Two explicit involutions

[Rows.lean](../../LocalPerfectoid/Questions/Q16/Rows.lean) numbers $\mathbf N$ by pairs and takes the ideal of subsets supported on finitely many rows. Any proposed greatest member misses a whole row. The ideal is countably generated, so the diagonal argument in [SixteenNextDescent.lean](../../LocalPerfectoid/Questions/Q16/SixteenNextDescent.lean) also excludes a greatest member of its orthogonal. This gives the nonexistence result above, independently of the earlier row-space construction.

For separation take the ideal of sets omitted by a fixed free ultrafilter. Its orthogonal consists of finite sets. The ideal itself is proper and has no greatest member modulo finite sets. The projection to the original chart of $K$ is universal even for targets with open relation charts, while the ambient v-sheaf quotient has no representable atlas relation.

These results classify the twisted involutions for all support ideals. The proposed general tests for arbitrary finite actions in §§1–4 still require separate formalization.

## Literature and scope

* [Scholze, *Étale cohomology of diamonds*](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf). Sections 7 and 10–11 supply the STD and descent results and the quotient criterion for a quasi-pro-étale equivalence relation. In particular Proposition 11.10 on sub-v-sheaves of diamonds also shows immediately that a categorical quotient must be a v-epimorphic image: the v-image is itself a diamond and universality forces the inclusion to split surjectively.
* [Caraiani, Gulotta and Johansson, *Vanishing theorems for Shimura varieties at unipotent level*, JEMS 25 (2023), §2.1](https://ems.press/content/serial-article-files/33009). Their Proposition 2.1.3 identifies the v-sheaf quotient for an affinoid perfectoid action with the spectrum of invariants. Their Theorem 2.1.2 treats a perfectoid space with a cover by invariant affinoids in the category of locally v-ringed spaces. The example above has no invariant affinoid neighborhood of its two points over $\infty$.
* The free-action observation on the question page is also a consequence of [S, 11.8]. The conditions here allow varying stabilizers.

The search for these notes did not locate a published proof of the entire criterion or the negative example. The text is a proposed proof for independent checking.

## Arbitrary actions on the two affinoid perfectoid sites

There is a direct sheaf test which avoids choosing a splitting atlas. It
asks for local representatives on a variable family of affinoid charts.
It works separately for the pro-étale and v-topologies, for a group
of any cardinality in the site universe.

Let \(X\) be a sheaf, \(G\) a group acting on it, and \(J\) the topology.
For \(x,y\in X(U)\) write \(x\sim y\) if the sieve of maps \(f:V\to U\)
such that \(g f^*x=f^*y\) for some \(g\in G\) is covering.
The sheafification of the presheaf of orbits is the sheaf quotient, by
the universal property of sheafification. Its projection is an epimorphism,
and two sections have equal image exactly when \(x\sim y\), by local
injectivity of the sheafification map and separatedness of the quotient.
These are `Orbit.desc`, `Orbit.invariant`, and `Orbit.eq_iff`.

On each candidate chart \(U_i\) choose a covering sieve \(S_i\). For every
\(f:V\to U_i\) in it give \(x_{i,f}\in X(V)\) with
\(x_{i,fk}\sim k^*x_{i,f}\) whenever \(k:W\to V\). Require the following.

* For every \(x\in X(U)\), maps \(u:V\to U\) for which there exist
  \(i\) and \(f:V\to U_i\) in \(S_i\) with \(u^*x\sim x_{i,f}\)
  generate a covering sieve.
* For every \(i,j\), form the relation on \(a:Z\to U_i\), \(b:Z\to U_j\)
  which holds if \(x_{i,ak}\sim x_{j,bk}\) for every \(k:W\to Z\) with
  \(ak\in S_i\) and \(bk\in S_j\). It must be represented by a perfectoid
  space pro-étale over both factors, with the universal property on all
  affinoid perfectoid tests.

Existence of such data is equivalent to the sheaf quotient being a diamond
(`Perf.Etale.orbit_iff` and `Perf.orbit_iff`). Indeed, the representatives glue to
sections of the quotient by compatibility. Conversely every quotient section
has this form by local surjectivity. The first test means that their maps
cover the quotient, and the second computes their pairwise relations by
separatedness on the intersection of the two pulled-back covering sieves.
The proof uses associated representables and does not require a
subcanonicity theorem. On a fixed atlas of \(X\), one may always take
the whole sieves and the evident restrictions. The first condition is then
automatic and the second is the sheaf union of translated relations
(`Orbit.single_match`, `Perf.Etale.fixed_atlas`, `Perf.fixed_atlas`).

These results do not assert the necessity of the fixed-atlas test, an
equivalence between the two sites for arbitrary actions, or the reduction
to ordinary opens in §§1–3.

## An exact categorical test by coherent values

For either topology there is also a test for the categorical quotient
using all invariant maps into diamonds. It does not ask whether any
specified arrow has a universal property. It can be more expensive than
the least-relation test of §4. It avoids the geometric image theorem
used in that argument.

Fix a diamond \(X\) with a group action. For an affinoid perfectoid test
\(U\), a *coherent choice* consists of one section \(z_f\in Y(U)\)
for every invariant \(f:X\to Y\) into a diamond, with
\(z_{hf}=h(z_f)\) for all maps to further diamonds. Restrict choices
componentwise on the test site.

Choose a small family of affinoid perfectoids \(U_i\) and coherent
choices \(z_i\) on them. Require every coherent choice on every test
to be locally the restriction of one of the \(z_i\). For each pair
\(i,j\), require that the relation
\[
 a^*z_{i,f}=b^*z_{j,f}\quad\text{for every invariant }f
\]
on \(a:Z\to U_i\), \(b:Z\to U_j\) be represented by a perfectoid space
pro-étale over both factors, with the universal property on all
affinoid perfectoid tests. The test is existence of this family
(`Perf.ResponseTest`).

Necessity follows by evaluation at the quotient map. Indeed a section of
a categorical quotient determines a coherent choice by applying the unique
descended maps, and coherence forces any choice to be recovered from its
quotient section this way.

For sufficiency, although the collection of targets may live in a larger
universe, the choices on each test form a small set. Record the entire
set of quadruples \((V,u,i,t)\) with \(u:V\to U\), \(t:V\to U_i\)
and \(u^*z=t^*z_i\). This is an injective code by local coverage and
separatedness of the targets. Thus coherent choices form a small sheaf
\(Q\), with gluing checked componentwise. The required family exhibits
\(Q\) as a diamond. The map \(q:X\to Q\) sending a section \(x\)
to \((f(x))_f\) is invariant, and its kernel is the intersection of
all invariant kernels. The projections \(e_f:Q\to Y\) satisfy \(e_fq=f\).
Coherence gives \(e_fe_q=e_f\), so joint injectivity yields
\(e_q=1\). For any other extension \(h\) of \(f\), coherence again
gives \(h=he_q=e_f\), proving uniqueness.

The formal statements `Perf.Etale.colimit_iff` and `Perf.colimit_iff`
use Mathlib's `HasColimit` on the single-object category of the group,
in the full subcategory of diamonds for the indicated topology.
`Orbit.sheaf_colimit` establishes the corresponding universal property in
ambient sheaves. The arguments do not assert that a categorical quotient
map is always an epimorphism in ambient sheaves.

## A least relation and comparison with the two colimits

[GroupCriteria.lean](../../LocalPerfectoid/Questions/Q16/GroupCriteria.lean)
states both tests together as `Perf.Etale.quotient_tests` for pro-étale
sheaves and `Perf.quotient_tests` for v-sheaves. The group may be
arbitrary in the chosen universe. The first test concerns Mathlib's
ambient sheaf colimit. The second concerns existence of the colimit in
the full subcategory of diamonds. The first test implies the second.

Here is a refinement of the categorical criterion. For each pair
of sections \(x,y\in X(U)\) put \(x\equiv y\) if \(f(x)=f(y)\)
for every invariant map \(f\) to a diamond. This defines a small
equivalence relation, even when all targets together form a larger
collection. Let \(L\) be the sheafification of the sectionwise quotient
by this relation. The projection to \(L\) is epic and identifies
exactly the given pairs. Indeed all invariant maps to diamonds factor
through it. If \(L\) is a diamond, it supplies the categorical quotient.

On **any fixed atlas** of \(X\), compare the pulled-back kernels
of all invariant maps to diamonds by inclusion. An invariant map \(q\)
realizes the least kernel precisely when its kernel on all sections is
\(\equiv\), by simultaneous local lifting of pairs and separatedness.
The latter condition says that the canonical factor \(L\to Y_q\)
is a monomorphism, as can be checked on local representatives. In
particular a least member exists if and only if \(L\) embeds into some
diamond. Every categorical quotient realizes the least kernel. If
\(q\) is epic in ambient sheaves, realizing the least kernel is both
necessary and sufficient, since then \(L\to Y_q\) is an isomorphism.
These facts are proved in [Least.lean](../../LocalPerfectoid/Questions/Q16/Least.lean)
and [LeastAtlas.lean](../../LocalPerfectoid/Questions/Q16/LeastAtlas.lean).

Two useful applications follow.

* If the intersection of all kernels on the given atlas is represented
  on every pair of charts by a perfectoid space pro-étale over both
  factors, the atlas composed with \(X\to L\) presents \(L\)
  as a diamond. This applies on both sites by
  [LeastFixed.lean](../../LocalPerfectoid/Questions/Q16/LeastFixed.lean).
* For any target class closed under subobjects, embeddability already
  suffices. The resulting equivalence is
  `Orbit.Least.quotient_iff_least`. For the usual category of diamonds
  in v-sheaves, closure is precisely
  [Scholze, Proposition 11.10](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf#page=57).
  This last geometric input is used here in prose, outside Lean.

The final equivalence of each `quotient_tests` makes the scope exact
without any subobject hypothesis. The space \(L\) is a diamond precisely
when a categorical quotient exists **and** every coherent choice as
above is locally given by a section of \(X\). For any categorical
quotient \(q\), evaluation at \(q\) identifies the latter condition
with \(q\) being epic in ambient sheaves. Neither of the two original
tests requires this extra condition.

## Comparison with all perfectoid spaces in Lean

The two tests also apply to actions on sheaves defined on **all**
perfectoid spaces in characteristic \(p\).
[PerfQuotient.lean](../../LocalPerfectoid/Questions/Q16/PerfQuotient.lean)
gives `Space.pro_quotient_tests` and `Space.v_quotient_tests`.
For each topology the sheaf colimit is a diamond exactly when the
affinoid orbit test succeeds, and the categorical colimit in diamonds
exists exactly when the affinoid coherent choice test succeeds.

* [PerfSite.lean](../../LocalPerfectoid/Questions/Q16/PerfSite.lean)
  takes all adic spaces locally covered by the affinoid perfectoid tests
  and all adic-space maps. Restrict a sieve along each map from an
  affinoid and test for covering on the affinoid site.
  [PerfGenerators.lean](../../LocalPerfectoid/Questions/Q16/PerfGenerators.lean)
  and [PerfCovers.lean](../../LocalPerfectoid/Questions/Q16/PerfCovers.lean)
  prove that the pro-étale topology so obtained is generated by open
  covers and finite jointly surjective pro-étale families of affinoids.
  For the v-topology one obtains exactly finite joint surjectivity on
  each affinoid test. The affinoid inclusion is a dense subsite and
  Mathlib's comparison lemma gives the equivalence of sheaf categories.
* [PerfLocal.lean](../../LocalPerfectoid/Questions/Q16/PerfLocal.lean)
  and [PerfGlue.lean](../../LocalPerfectoid/Questions/Q16/PerfGlue.lean)
  prove that a compatible assignment of adic-space maps on all affinoid
  perfectoid tests over a perfectoid space comes from a unique map out
  of that space. One glues on the open charts using Tau Ceti's
  pre-adic gluing theorem, detecting agreement on the overlaps by
  smaller rational charts. This proves that the same spaces represent
  the kernel relations on all tests in
  [PerfPair.lean](../../LocalPerfectoid/Questions/Q16/PerfPair.lean).
* [PerfAtlas.lean](../../LocalPerfectoid/Questions/Q16/PerfAtlas.lean)
  and [PerfCompare.lean](../../LocalPerfectoid/Questions/Q16/PerfCompare.lean)
  use a small family of affinoid charts. Local lifting and the kernel
  condition are imposed on every perfectoid space. This definition
  is preserved and reflected by restriction. In
  [PerfPresentation.lean](../../LocalPerfectoid/Questions/Q16/PerfPresentation.lean)
  the sheafification of the pointwise quotient of the coproduct of
  the representable presheaves by this pro-étale relation is shown to
  give exactly the target sheaf. The kernel condition ensures sectionwise
  injectivity of the presheaf comparison, and local surjectivity is
  equivalent to the atlas covering condition.
* [PerfTransfer.lean](../../LocalPerfectoid/Questions/Q16/PerfTransfer.lean)
  restricts the equivalence to the full subcategories of diamonds and
  transfers both colimit problems.

These results use the effective atlas formulation of diamonds. Passing
from an arbitrary single presenting space in the literature to its
affinoid charts, and effectiveness for relations given before specifying
their quotient, can also be justified by
[Scholze, Proposition 11.3](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf#page=54).
The full-site comparison above does not require the corresponding
subcanonicity or effectiveness theorem for arbitrary relations. It
compares the affinoid and full sites separately for each topology, and
does not identify the two topologies' categories of diamonds with one
another.

## Faithful actions of order two

The [involution comparison](../../LocalPerfectoid/Questions/Q16/Involution.lean) sends the generator of $C_2$ to an endomorphism $s$ with $s^2=1$. A cocone on the resulting functor from the one-object group category amounts to a map $q$ with $qs=q$. Hence the group colimit exists precisely when the coequalizer of $s$ and the identity exists. The proof constructs the comparison isomorphism. It applies independently in ambient sheaves and in the full subcategory of diamonds.

[Transport across the basis equivalence](../../LocalPerfectoid/Questions/Q16/CyclicTransfer.lean) carries these two assertions to the full site. Apply this separately to the pro-étale and v-topologies. For each prime, take the characteristic-$p$ Hahn series field of [Problem 15](../../LocalPerfectoid/Questions/Q15/HahnPerfect.lean). It is complete by spherical completeness and perfectoid by perfection. Theorem [actual_action](../../LocalPerfectoid/Questions/Q16/ActualAction.lean) now realizes the same two-sheet involution for both sites, without a field hypothesis.

For a support ideal $I$ the sheaf colimit is a diamond exactly when $I$ has a greatest element modulo finite sets. The categorical colimit in diamonds exists exactly when $I^\\perp$ has one. Two choices give faithful actions, including at $p=2$.

* For `boundedRows` neither condition holds, giving `no_quotient`.
* For the ideal of sets outside a fixed free ultrafilter only the second condition holds, giving `categorical_only`.

In both cases the ambient quotient fails to be a diamond. A nonfaithful action of $C_2$ would be trivial, with the original diamond as its ambient colimit. This proves faithfulness.
