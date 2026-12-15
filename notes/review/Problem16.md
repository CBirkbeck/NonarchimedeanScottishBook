# Problem 16. Finite quotients of diamonds

A proposed mathematical solution for review. The topological obstruction in §5 has been checked in Lean. The [two-sheet gluing and its quotient for arbitrary adic targets](../../LocalPerfectoid/Questions/Q16/AdicQuotient.lean) are also checked. The diamond-theoretic arguments remain mathematical proofs. No priority claim is intended.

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

The Lean proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. The passage from diamonds to the topological obstruction still uses [S], in particular the correspondence between profinite sets and affinoid pro-étale spaces over $D$, existence of atlases, and effectiveness of pro-étale equivalence relations. The categorical nonexistence assertion itself is not a Lean theorem in these files.

## The ambient coequalizer in Lean

Use the category of characteristic-$p$ affinoid perfectoid pairs, with all morphisms between their adic spaces. For an adic space take the associated sheaf of its presheaf of maps from these tests. A sieve covers if after every base change to a test it contains a finite jointly surjective family. [AffFibres.lean](../../LocalPerfectoid/Questions/Q16/AffFibres.lean) proves that it suffices to test the original sieve. The completed tensor product over the common affinoid is perfect by continuity of inverse Frobenius and the adic fibre product lifts every compatible pair of points.

Let $K=\beta\mathbf N$, $K^*=K\setminus\mathbf N$ and $P_S=K^*\cup S$. In the sheaf associated to the profinite chart for $K$, take the subsheaf generated by the maps from $P_S$ for $S\in I$. Glue two copies of the chart sheaf along this subsheaf. On the probe $P_U$ the two maps agree exactly when $U\in I$. For the converse direction, local factorization gives a finite jointly surjective family. Its images at principal points place $U$ inside a finite union of members of $I$. This is [v_kernel](../../LocalPerfectoid/Questions/Q16/PerfectoidSite.lean).

To identify this gluing with the quotient, one needs descent for the two closed sheets of the profinite double along $K^*$. A map landing in a closed profinite subspace factors through its chart by bounded extension of continuous functions and clopen idempotents. Intersecting the supports of the points over a closed subset gives a perfectoid quotient realizing its inverse image. Thus the two closed sheets give a v-cover. [OpenPush.lean](../../LocalPerfectoid/Questions/Q16/OpenPush.lean) handles the gluing along opens of the original adic space. The two universal properties and the overlap equations prove [v_quotient](../../LocalPerfectoid/Questions/Q16/Ambient.lean) for every target v-sheaf. This computes the ambient quotient. The next argument verifies the target tests using closed probes.

## Atlas tests for the twisted involution

[ProCriteria.lean](../../LocalPerfectoid/Questions/Q16/ProCriteria.lean) gives both criteria for the two-sheet example. For a target class containing all the explicit pro-étale presentations below and contained in the class admitting relation atlases, the v-sheaf quotient belongs to that class exactly when $I$ has a greatest element modulo finite sets. The categorical quotient exists exactly when $I^\perp$ has such an element. The morphisms are all maps of v-sheaves.

* For necessity, take two maps from the Stone chart into a target with a relation atlas. Suppose they agree on $P_S$ for every finite $S$. Lift the maps simultaneously to atlas charts after a finite jointly surjective family. On each member, [the relation bound](../../LocalPerfectoid/Questions/Q16/RelationBound.lean) gives a single agreement set containing, up to a finite error, every other agreement set restricted to the principal points in that image. Taking the union over the family gives the required greatest element. This uses open affinoid charts on the relations and does not require their quasi-compactness.
* For sufficiency write the ideal as $\{S\mid S\cap J\text{ finite}\}$. The cross relation is represented by an open in a profinite chart, covered by the pieces $P_{J^c\cup H}$ for finite $H$. [ProProbe.lean](../../LocalPerfectoid/Questions/Q16/ProProbe.lean) constructs cofiltered diagrams of clopen neighbourhoods with étale structure maps and proves the required limit property for each closed probe. This gives the positive models with pro-étale projections.
* For the ideal dual to a free ultrafilter, [Separation.lean](../../LocalPerfectoid/Questions/Q16/Separation.lean) proves that the projection to the Stone chart is universal even for all targets with relation atlases. The ambient v-sheaf quotient admits no such atlas. This example separates the two criteria. The different example of §5 uses a separate compactness obstruction.

## Literature and scope

* [Scholze, *Étale cohomology of diamonds*](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf). Sections 7 and 10–11 supply the STD and descent results and the quotient criterion for a quasi-pro-étale equivalence relation. In particular Proposition 11.10 on sub-v-sheaves of diamonds also shows immediately that a categorical quotient must be a v-epimorphic image: the v-image is itself a diamond and universality forces the inclusion to split surjectively.
* [Caraiani, Gulotta and Johansson, *Vanishing theorems for Shimura varieties at unipotent level*, JEMS 25 (2023), §2.1](https://ems.press/content/serial-article-files/33009). Their Proposition 2.1.3 identifies the v-sheaf quotient for an affinoid perfectoid action with the spectrum of invariants. Their Theorem 2.1.2 treats a perfectoid space with a cover by invariant affinoids in the category of locally v-ringed spaces. The example above has no invariant affinoid neighborhood of its two points over $\infty$.
* The free-action observation on the question page is also a consequence of [S, 11.8]. The conditions here allow varying stabilizers.

The search for these notes did not locate a published proof of the entire criterion or the negative example. The text is a proposed proof for independent checking.
