# Seven further questions

The accompanying solution modules combine results already in the question layout, proofs from the [tower branch at 64e11e0](https://github.com/CBirkbeck/NonarchimedeanScottishBook/tree/64e11e0b3169ff7e26139a4111f6385aff1c42cc) and extensions recorded below. Import paths have been adapted to the question folders. The new comparisons use the existing theorem names. The support ideal in 16 is called `SupportIdeal` here to distinguish it from a ring ideal. The main project builds all seven targets together. Each challenge states one selected result. The links below record the stronger results available after importing each solution.

## 16. Quotients

[Topology](../LocalPerfectoid/Questions/Q16/SixteenNext.lean) classifies the compact supports of a locally profinite equalizer over $\beta\mathbf N$. With $K_S$ the remainder together with the principal points in $S$, the possible ideals are $H_J=\{S: S\cap J\text{ is finite}\}$. The [descent argument](../LocalPerfectoid/Questions/Q16/SixteenNextDescent.lean) treats compact covers.

[Quotient.lean](../LocalPerfectoid/Questions/Q16/Quotient.lean) proves the universal properties in an ambient category with a full class of targets $D$. Glue two copies of $K$ along a union $E$ of probes $K_S$, $S\in I$. The input square is a pushout and a pullback. The probes jointly detect equality on $E$, and $K_S$ factors through $E$ precisely for $S\in I$. The pullback computes the agreement ideal of the two arrows into the pushout. The pushout gives existence and uniqueness of the extension of every agreeing pair. For $D$ assume that equalizers of pairs agreeing on the finite probes admit the indicated locally compact presentations and that each $H_J$ has a model in $D$.

* For $D$ stable under isomorphism, the ambient quotient belongs to $D$ exactly when $I$ has a greatest element modulo finite sets.
* If the ambient quotient coequalizes the action universally, a quotient in $D$ exists exactly when $I^\perp$ has a greatest element modulo finite sets. Indeed a universal arrow gives the least realizable enlargement of the agreement ideal by comparison with every model $H_J$. Conversely every agreeing pair into $D$ extends uniquely across the model of a least enlargement.
* The complements of the sets in a free ultrafilter give a strict separation of these criteria.

Instantiating the effective gluing, the ambient coequalizer and the target hypotheses for diamonds is still required. See the [geometric argument](https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/64e11e0b3169ff7e26139a4111f6385aff1c42cc/notes/review/Problem16Advance.md).

## 18. Completion from the finite levels

[Completion.lean](../LocalPerfectoid/Questions/Q18/Completion.lean) constructs a separated completion of the algebraic direct limit. Simultaneous representatives give the norm estimates, and the canonical embeddings are isometric with dense union. [Affinoid.lean](../LocalPerfectoid/Questions/Q18/Affinoid.lean) derives isometry from finite injectivity for complete ultrametric affinoids equipped with power-multiplicative norms. Tau Ceti gives a closed embedding. The linear map and its inverse on its image have uniform bounds. Applying the two bounds to $x^n$ and taking $n$ arbitrarily large removes both constants. No hypothesis on the value group is used. The result is the [finite-level trace test](Problem18.md) for the constructed limit. Starting with a local system still requires constructing its frame tower and comparing the chosen topology.

## 20. Descending the approximation

The [absolute integral closedness result](../LocalPerfectoid/Questions/Q20/TwentyImproved.lean) covers all integral Swan-seminormal extensions over such a perfectoid Tate base. [Descent for presentations](../LocalPerfectoid/Questions/Q20/TwentyDescent.lean) and [the cover criterion](../LocalPerfectoid/Questions/Q20/TwentyDescentCover.lean) treat nonsplit equations with additional hypotheses.

[FixedApproximation.lean](../LocalPerfectoid/Questions/Q20/FixedApproximation.lean) proves a separate descent theorem. Suppose Frobenius on $S/p$ is onto and there is a uniform $k$ such that whenever $f=x^p+pz$, some $h\in\sqrt{(f)}$ satisfies $(h-x)^{p^k}\in pS$. For **every** finite group $G$ acting on $S$, the same assertion holds in $S^G$, with a possibly larger uniform exponent. Zero divisors and $p$-torsion are allowed.

Write $N=|G|$, $m=v_p(N)$ and $q=p^m$. By induction choose $y\in\sqrt{(f)}$ with $y^{p^{k+m+1}}=f^{p^k}$ modulo $p$. In each step take a root modulo $p$, then apply the hypothesis to keep the new approximation inside the same radical. In the orbit polynomial $\prod_{g\in G}(T+gy)$ take the coefficient of $T^{N-q}$, multiplied by an integer inverse of $\binom Nq$ modulo $p$. Call the result $b$. All conjugates vanish modulo $\sqrt{(f)}$, so $b$ belongs to this radical. After applying the $(k+m+1)$-fold Frobenius modulo $p$, the conjugates all agree and the normalized coefficient equals $x^{p^{k+m+1}}$. For invariant $a,d$, a divisibility $a\mid d$ upstairs gives $a\mid d^N$ downstairs by taking the product over the group. Applying this twice proves the assertion with exponent $k+m+1+N$.

This descends the hypothesis of the [collision theorem](../LocalPerfectoid/Questions/Q20/TwentyAdvance.lean). An arbitrary perfectoid lattice still needs a proof of that hypothesis, and the general splitting presentations still need to be constructed. See the [proposed argument](review/Problem20.md).

## 21. The finite étale tower

[The tower theorem](../LocalPerfectoid/Questions/Q21/TwentyOneMain.lean) gives a negative answer to the ring implication for every prime, including two. The [statement](../LocalPerfectoid/Questions/Q21/TwentyOneQuestion.lean) includes finite free étale transitions of affinoids and the full power-bounded plus rings, density on both rings and integral elements, and perfectoid completed residue fields everywhere. The limit is uniform and fails to be perfectoid at any prime. A tangent vector rules out a perfectoid atlas for the presentation. The original stably uniform example is a different ring. The [stalk argument](../LocalPerfectoid/Questions/Q21/Stalk.lean) extends the tangent to a map from the stalk to the dual numbers. The second component of the tangent on the branch parameter is one, whereas every $p$-th power in the dual numbers has zero second component. This gives a single global section whose germ has no $p$-th root. The [sheafification theorem](../LocalPerfectoid/Questions/Q21/Sheafification.lean) uses the isomorphism on stalks for ordinary sheafification in commutative rings. The image of that same section has no root on any open neighbourhood. Any perfectoid Tate ring isomorphic to the sections on such a neighbourhood would have characteristic $p$, forcing its perfectoid prime to be $p$ and its Frobenius to be surjective. The strengthened tower statement includes this obstruction for every pair of definition. This proves a claim about the ordinary associated sheaf of rings. The original presheaf still needs a proof of sheafiness, and the comparison with a categorical limit of adic spaces is separate. See the [tower argument](https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/64e11e0b3169ff7e26139a4111f6385aff1c42cc/notes/Problem21.md).

## 25. The Gauss path

[The polydisc theorem](../LocalPerfectoid/Questions/Q25/TwentyFivePoint.lean) constructs the completed Gauss field for a finite flat self-map of a closed polydisc over a perfectoid field. Perfectoidness is equivalent to vanishing of the entire Jacobian of the $d$-th iterate on the special fibre, where $d$ is the number of variables. Perfection of the ordinary residue field is another equivalent test. [The component argument](../LocalPerfectoid/Questions/Q25/TwentyFiveComponents.lean) treats several generic points with specified reduction data. Constructing these data, controlling density on arbitrary affinoids and comparing base changes remain. See the [boundary analysis](https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/64e11e0b3169ff7e26139a4111f6385aff1c42cc/notes/Problem25Boundary.md).

## 30. Stalk obstruction

[The coordinate criterion](../LocalPerfectoid/Questions/Q30/ThirtyConstruction.lean) produces the sequences in the [derivation obstruction](../LocalPerfectoid/Questions/Q30/ThirtyDual.lean) from bounded ordinary coordinates with prescribed derivatives. The [patching](../LocalPerfectoid/Questions/Q30/ThirtyPatching.lean) and [chart estimates](../LocalPerfectoid/Questions/Q30/ThirtyNextChart.lean) are additional ingredients. The [proposed domain](Problem30Stalk.md) still needs a construction in Lean with its analytic estimates, strong noetherianity and the comparison with the actual stalk. These theorems alone do not give an unconditional example.

## 39. Full products with denominator one

[The finite-module argument](../LocalPerfectoid/Questions/Q39/ThirtyNine.lean) reduces annihilation on a directed colimit to uniform annihilation on a refinement of each finite stage. Its diagonal list lowers the denominator, but projects only onto selected pairs of generators.

[Prism.lean](../LocalPerfectoid/Questions/Q39/Prism.lean) compares one changed index on alternating tuples by inserting the two source labels and wedging with the coordinate at the changed index. [IntegralPrism.lean](../LocalPerfectoid/Questions/Q39/IntegralPrism.lean) controls the powers throughout. If the source and intermediate ideals are $I,J$, and $IH\subseteq J$, the correction in arity $k+1$ has entries in
$$
 HJ^k I^{k+2}\subseteq (IJ)^{k+1}.
$$
Changing indices one at a time gives an integral boundary. Pull the intermediate primitive back along the second projection to the full product, then subtract the scalar times this boundary primitive. [ProductRefinement.lean](../LocalPerfectoid/Questions/Q39/ProductRefinement.lean) proves that the resulting primitive works for the first projection. The same list works for all classes in a given positive degree. No factorials are inverted. The remaining geometric input is the [identification with blowup cohomology](review/Problem39Modules.md).
