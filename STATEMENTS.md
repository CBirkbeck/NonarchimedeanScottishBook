# Comparing the Lean statements with the Scottish Book

The [question index](LocalPerfectoid/Questions/README.md) now gives a folder for each of Questions 1–40. Implemented main-project questions have an explicit `Challenge.lean` proposition and a `Solution.lean` comparison against the existing proof. The challenge excludes that question's final proof module; shared prerequisite definitions and lemmas remain available. Question 7 preserves its separate upstream Comparator workflow. Partial targets retain the limitations described below.

This review uses [Kedlaya’s numbered entries](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book), including the proposers’ comments. The comparison of the English with mathematics is a human-readable argument. The comparisons between the Lean propositions below are kernel-checked. An axiom audit alone cannot determine whether an English question has been translated faithfully.

## The field questions

[FieldQuestions.lean](LocalPerfectoid/Shared/FieldQuestions.lean) isolates the propositions. Its sole local import is [TameModel.lean](LocalPerfectoid/Shared/TameModel.lean), which constructs the ambient field. It imports none of the proposed solutions, the sparse series or the explicit presentation of the tame field. The solutions are compared with these propositions in [UniformStatements.lean](LocalPerfectoid/Questions/Q01/UniformStatements.lean) and [TameStatements.lean](LocalPerfectoid/Shared/TameStatements.lean). [Audit.lean](Audit.lean) also checks the combined signatures after importing the project.

### 1. Does a multiplicative norm induce the given topology?

| Book condition | Lean formulation |
| --- | --- |
| Commutative nonarchimedean Banach ring | `NormedCommRing`, `IsUltrametricDist` and `CompleteSpace` on the original structure. |
| Underlying ring is a field | `IsField A`. The input norm need only be submultiplicative. No multiplicative field norm or continuity of inversion is supplied. |
| Uniformity | A ring norm with the original topology and the power identity for **every** positive integer. Topological equivalence suffices even if equivalence is read more strongly. [UniformHuber.lean](LocalPerfectoid/Questions/Q01/UniformHuber.lean) derives this hypothesis separately from boundedness of the power-bounded elements. |
| Conclusion | A separating real ring norm with value one on one, the multiplication identity and the ultrametric inequality, inducing exactly the given topology. The conclusion also asserts completeness for this new norm. |

The theorem `answer1` is universe-polymorphic. No ground field, scalar homogeneity, characteristic or density condition on the value group is assumed. The discrete case uses the trivial absolute value. The [paper, Definition 1.6](https://arxiv.org/pdf/1602.09004#page=2) reserves “nonarchimedean field” for the nondiscrete case. In that case `problem1_nondiscrete` proves the existence of an element with new norm strictly between zero and one. The topology of a discretely valued field can of course be nondiscrete.

### 23 and 36. Which field, which maps and which tame extension?

For each prime $p$, including $2$, the base is literally `LaurentSeries (ZMod p)`. The parameter is the image of the rational function $X$, whose additive order is one. Expressing the norm with base $2$ gives the usual topology. The ambient field is the uniform completion of the algebraic closure with its extended norm. The construction proves algebraic closedness of that completion and density of the algebraic elements over $\mathbf F_p(t)$. The concrete statements use this canonical model. They do not include a transport theorem for separately presented isometric copies.

The reference proposition `IsCompletedTame` takes the topological closure of a union inside this field. Each extension in that union is finite **and separable** over the embedded Laurent series field, with relative index of multiplicative value groups coprime to $p$. The base residue field is finite, hence perfect, so the residual separability condition is automatic. The index is $[|L^\times|:|F^\times|]$, with zero for infinite index, which cannot be coprime to a prime. No condition of prime-to-$p$ **extension degree** is imposed. Unramified extensions of degree $p$ are allowed.

The solution uses the completion of the field obtained by adjoining algebraic constants and all roots of the parameter of order prime to $p$. [TameIndex.lean](LocalPerfectoid/Shared/TameIndex.lean) proves equality with the closure defined by indices. [TameSeparable.lean](LocalPerfectoid/Shared/TameSeparable.lean) proves equality even when separability is explicit. The theorem `answers23_36` proves existence and uniqueness of the field in the reference proposition and checks all four implications for every field satisfying it.

| Question | Quantifiers and outcome |
| --- | --- |
| 23 | The universal implication uses continuity and `IsIntegral` over the completed **field**. Lean proves its negation. The witness in `problem23` is even an isometric automorphism with transcendental parameter image. |
| 36, necessary? | False even with continuity, by the same witness. |
| 36, sufficient? | True for continuous endomorphisms. An actual ring equivalence is supplied with the specified forward map and continuity in both directions. The proof assumes no isometry. |
| 36 without continuity | False even for an endomorphism fixing $t$. Comparing it with the identity rules out every characterisation depending only on $f(t)$. |
| 36, general criteria | For continuous maps, `problem36_criterion` is an equivalence using Taylor coefficients over $\mathbf F_p(f(t))$. For abstract maps, `problem36_abstract_criterion` tests algebraic generation by the image of any algebraically generating set. |

The [additive-polynomial criterion](LocalPerfectoid/Questions/Q36/Additive.lean) characterises surjectivity and every strict positive upper bound on the distance to the image. The coefficients range over the field generated by the image parameter. The [finite minima](LocalPerfectoid/Questions/Q36/Minima.lean) decrease to the distance. [Parameter topology](LocalPerfectoid/Questions/Q36/Density.lean) proves density and the Gδ property for automorphisms. For density of proper parameters the [proof note](notes/Problem36Parameters.md) supplies the external Kedlaya–Temkin existence theorem used as a hypothesis in Lean.

A field endomorphism is unital. It need not be linear over the Laurent series field. Such linearity would force the parameter to be fixed. Problem 23 says continuous, while 36 leaves continuity implicit or absent. This is why both categories are covered.

## Scope of earlier entries

The links lead to statements and their underlying definitions. The parent project's axiom audit covers these modules except for the separately pinned development for 7. The scope comparison below does not independently formalise alternative conventions.

| Entry | What the formalisation establishes and where the interpretation matters |
| --- | --- |
| [2](SCOPE.md) | [`negative_answer`](LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean) proves that perfectoidness of the adic spectrum does not imply perfectoidness of a complete stably uniform sheafy Tate domain. The [two-chart construction](LocalPerfectoid/Questions/Q02/Sheafy.lean) works over every $\mathbf C_p$. The earlier eight-chart examples are nonsheafy. For sheafy presentations in characteristic $p$ the [positive descent theorem](LocalPerfectoid/Shared/StableDescent.lean) applies. The optimal splitting constant for the [tilted construction](notes/Problem2Sheafy.md) remains a claim in prose. |
| [3](LocalPerfectoid/Questions/Q03/InvariantFixed.lean) | Group elements act by continuous ring automorphisms on a complete Hausdorff perfectoid Tate ring. The group order may be divisible by $p$. |
| [4](LocalPerfectoid/Questions/Q04/FibreStableOpen.lean) | The dense perfectoid locus is an actual proper principal Zariski open in a sheafy affinoid. |
| [6](LocalPerfectoid/Shared/FibreStableResults.lean) | The obstruction to splitting is stronger than the required obstruction to a continuous Banach module splitting. |
| [7](LocalPerfectoid/Questions/Q07/README.md) | Birkbeck–Torzewski’s finite-jet example supplies a sheafy uniform Tate pair and a nonuniform rational localisation. The separate upstream Lean version was not replayed during this review. |
| [8](LocalPerfectoid/Shared/OtherProblem8.lean) | The general Huber-ring comparison uses uniformity of all completed rational sections. For Tate rings the result identifies this with the named stable uniformity predicate. |
| [10](LocalPerfectoid/Questions/Q10/OtherProblem10.lean) | The spectrum is nonempty and analytic. The ring has no topologically nilpotent unit. |
| [12](LocalPerfectoid/Questions/Q12/InvariantSpectra.lean) | The orbit spaces have quotient topology, the maps are restriction of valuations and the action preserves the plus ring for the adic spectrum. |
| [17](LocalPerfectoid/Questions/Q17/OtherContraction.lean) | The maximal ideal contracts to a nonmaximal zero ideal for both requested classes. The theorem uses the canonical map into the completed rational chart. Plus rings are implicit in this ring-level formulation. |
| [21](LocalPerfectoid/Questions/Q21/ResidueCriterion.lean) | The completed residue field test alone fails, even for the space by [34](LocalPerfectoid/Shared/AdicFibreResults.lean). The criteria involve simultaneous global approximations. The [finite étale tower](LocalPerfectoid/Questions/Q21/TwentyOneMain.lean) gives a ring counterexample for every prime. At one point, the associated sheaf of rings has no perfectoid ring of sections on any open neighbourhood, at any prime. Sheafiness of the original presentation is a separate question. |
| [22](LocalPerfectoid/Questions/Q22/FinitePreservation.lean) | Module finiteness is compared with that of the actual tilted map for continuous morphisms of perfectoid Tate rings at a common prime. The integral perfectoid setting lies outside this statement. |
| [24 and 28](LocalPerfectoid/Shared/Problem28.lean) | A strict inclusion by multiplication with closed image becomes zero on a nonempty rational open. The completed ring there is nonzero and the map explicitly fails flatness. |
| [32](LocalPerfectoid/Questions/Q32/IndMain32.lean) | The strict Tate convention allows every quotient of a finite-variable unit Tate algebra by **any** ideal. [The direct check](Audit.lean) gives the sheaf condition for every ring of integral elements and compatible pair of definition. No reducedness or seminormality is assumed. The [weighted version](LocalPerfectoid/Questions/Q32/Polyradius.lean) covers radii in the divisible hull of the value group, and proves descent along a continuous linear splitting. Constructing the [extension for all other radii](notes/Problem32Radii.md) remains in prose. |
| [34](LocalPerfectoid/Shared/AdicFibreSpace.lean) | Fibres are categorical adic pullbacks along the completed residue pair at **every** point, retaining its valuation ring. Higher ranks are included. Such a point spectrum can itself contain generalisations. The nonfinite affinoid counterexample contradicts the affinoid comment under this convention. |
| [35](LocalPerfectoid/Questions/Q35/Problem35.lean) | The counterexample even rules out a bijection on spectra with the required compatible bicontinuous residue field isomorphisms. A continuous unital map from a Tate ring forces its target to be Tate. |
| [40](LocalPerfectoid/Questions/Q40/AdicTowerTilde.lean) | The constant identity tower is allowed by the general question. The tilde-limit test includes compatible projections, topology and local density from the [ring colimit](LocalPerfectoid/Questions/Q40/AdicTowerRingImage.lean). The motivating tower of abelian varieties is a separate case. |

For background on these conventions see [Buzzard–Verberkmoes, Proposition 13](https://arxiv.org/pdf/1404.7020#page=8), [Kedlaya–Liu, Definition 2.2.15](https://arxiv.org/pdf/1301.0792#page=33) and [Blakestad et al., Definition 2.1](https://arxiv.org/pdf/1804.04455#page=4).

## 9. Finite étale morphisms and stable uniformity

[NineQuestion.lean](LocalPerfectoid/Shared/NineQuestion.lean) states the general question before importing the construction. The source and target range over Huber pairs. `Pair.Hom.IsFiniteEtale` checks module finiteness, algebraic étaleness, the finite module topology and equality of the target plus ring with the integral closure of the image of the source plus ring. The condition on rational sections quantifies over all rational opens. The comparison `question9_iff_charts` checks the formulation using all completed rational localisations with numerators generating an open ideal.

[NineMain.lean](LocalPerfectoid/Questions/Q09/NineMain.lean) negates that question in universe zero. Its stronger witness `problem9_complete` includes both Hausdorff and completeness hypotheses and both plus rings are the whole rings. The source proof covers arbitrary denominators and arbitrary finite sets of numerators. The failure uses one numerator, the parameter defining the topology. There is no Tate hypothesis in the book statement. The example is nonanalytic and non-Tate. The [Tate descent theorem](LocalPerfectoid/Questions/Q09/Descent.lean) applies to faithfully flat finite étale maps. The [splitting criterion](LocalPerfectoid/Questions/Q09/SplittingCover.lean) gives ascent over any available stably uniform splitting cover satisfying its hypotheses. The [general analytic ascent argument](notes/Problem9Tate.md) remains in prose. The proof also makes no claim about commutation of stable uniformity with arbitrary base change.

## 11. Scalar extension of an open immersion

The [theorem](LocalPerfectoid/Questions/Q11/ElevenMain.lean) constructs complete nontrivially valued ultrametric fields with a normed extension and a countable atlas inside a bidisc. A single such example negates the universal question. The atlas consists of Laurent subdomains glued along full intersections. [Separatedness](LocalPerfectoid/Questions/Q11/ElevenSeparated.lean) is the closed diagonal criterion, proved by surjectivity of the maps from the affinoid products. [Scalar extension](LocalPerfectoid/Questions/Q11/ElevenBaseChange.lean) uses the universal property for continuous maps to complete ultrametric normed algebras. It includes the overlap objects and [restriction maps](LocalPerfectoid/Questions/Q11/ElevenCompatibility.lean).

[Open immersion](LocalPerfectoid/Questions/Q11/ElevenAtlas.lean) means that the inclusion identifies the functor on all strict affinoids with that of an admissible open of the bidisc. The candidate open can have any admissible covering. Tests use all affinoid algebras, including nonreduced ones, all algebra maps and all maximal ideals. The equivalence with a finite-subcover test for the chosen atlas is a theorem. [StrongSite.lean](LocalPerfectoid/Questions/Q11/StrongSite.lean) compares this predicate with the actual covering relation of Tau Ceti’s strong classical affinoid site. [SheafUnion.lean](LocalPerfectoid/Questions/Q11/SheafUnion.lean) further proves equivalence to the union being a principal closed sieve on the strong site and to the universal gluing condition for sheaves of sets. The [pasted G-spaces](LocalPerfectoid/Questions/Q11/OpenEmbedding.lean) and [sheaf of compatible ring sections](LocalPerfectoid/Questions/Q11/PastedSheaf.lean) implement the [gluing comparison](notes/Problem11Lean.md) for the specific diagrams. They use a general ambient sheaf of rings. A general category of rigid spaces and scalar extension functor are outside the result.

## 26. Acyclic coherent modules on a nonaffinoid perfectoid space

[TwentySixMain.lean](LocalPerfectoid/Questions/Q26/TwentySixMain.lean) uses an object of Tau Ceti’s category of adic spaces. The local [perfectoid predicate](LocalPerfectoid/Questions/Q26/TwentySixPerfectoid.lean) requires an open cover by affinoids isomorphic to spectra of sheafy pairs with complete Hausdorff perfectoid Tate rings. The prime is two. The example is quasicompact and spectral and admits no affinoid presentation, even if the prospective presentation is allowed to be incomplete.

The module input uses the actual sheaf of analytic rings on the site of all opens. The conclusion is that Mathlib’s positive-degree sheaf cohomology groups are subsingletons. The comparison in `question26` asks for every locally finitely presented module. Every coherent module is locally finitely presented. The stronger `exists_quasicoherent` treats arbitrary quasi-coherent modules, including infinite presentations, and all opens. The result concerns the analytic structure sheaf, with no assertion about the integral structure sheaf, a different site or a fixed choice of maximal plus rings.

## 5. Witt vector extension

[FiveQuestion.lean](LocalPerfectoid/Questions/Q05/FiveQuestion.lean) fixes the prime and quantifies over stably uniform Tate rings with a continuous scalar action of $\mathbf Q_p$. On the characteristic-$p$ side it uses a complete Hausdorff perfectoid Tate ring with a Huber pair. The two $\mathbf Z_p$-algebra structures come from restriction to the actual power-bounded subring of the first input, and from the canonical Witt vector map for the plus ring of the second. The tensor product uses these scalar maps, followed by adic completion at the principal ideal generated by $p$ and localisation away from $p$. The topology on the localisation uses the image of the completed tensor as the ring of definition.

[FiveMain.lean](LocalPerfectoid/Questions/Q05/FiveMain.lean) proves the negation for **each** prime in universe zero. The separate existential theorem also requires completeness and Hausdorffness of the first input. The example uses a perfectoid ring of bounded sequences, with the whole power-bounded subring as plus ring. No field condition on this input occurs in Hansen's question. The obstruction is failure of uniformity on a rational chart. This makes no assertion about uniformity on the whole target, or about the special finite étale case in Hansen's comment.

The smaller integral model uses an algebraic tensor over the integers. The [comparison theorem](LocalPerfectoid/Questions/Q05/FiveTensor.lean) identifies its completion with the required completed tensor over the $p$-adic integers. [FiveCompleted.lean](LocalPerfectoid/Questions/Q05/FiveCompleted.lean) treats the topology after inversion. See the [five-page proof](notes/Problem5.pdf).

## 37. Excellence of a Tate algebra

The [question](LocalPerfectoid/Questions/Q37/ThirtySevenQuestion.lean) imports just the Tau Ceti definitions of strong noetherianity and excellence and their dependencies. The topology of the base is a complete separated nonarchimedean Tate topology. The conclusion uses the ring `restrictedMvPowerSeriesCompletion 1 A` with **one** variable, with algebraic excellence in both premise and conclusion. The [existence theorem](LocalPerfectoid/Questions/Q37/ThirtySeven.lean) constructs a field of characteristic two and proves all hypotheses. The topology is nonuniform. The structure `Field` here refers to the ring operations, without a multiplicative field norm.

[ThirtySevenStrong.lean](LocalPerfectoid/Questions/Q37/ThirtySevenStrong.lean) proves noetherianity for all finite numbers of restricted variables. [ThirtySevenExcellent.lean](LocalPerfectoid/Questions/Q37/ThirtySevenExcellent.lean) proves excellence for arbitrary fields in universe zero. The failure of the G-ring property uses the actual completed local ring. An injective map of formal power series into that completion suffices, with the correct restriction on convergent series. The argument neither assumes nor produces a noetherian ring of definition. That condition is part of Gabber's additional suggestion, outside the stated problem. See the [three-page proof](notes/Problem37.pdf).

## Additional results on 16, 18, 20, 21, 25, 30 and 39

The [proof guide](notes/SevenQuestions.md) distinguishes the earlier targets below from the extensions, including the conditional categorical quotient criteria, the canonical completed tower, fixed-ring descent, the Gauss path and the integral homotopy for product refinements.

## 16. The topological obstruction

[SixteenMain.lean](LocalPerfectoid/Questions/Q16/SixteenMain.lean) proves an obstruction to a simultaneous family of continuous comparisons. It applies to a locally compact topology on a kernel relation pulled back along **any** compact cover, with continuity of the diagonal and the row maps. The spaces, gluing, failure of quasi-separatedness, action and test relations are constructed in the imported files. This is the topological step in Section 5 of the [proposed solution](notes/review/Problem16.md). No assertion about a category of diamonds is encoded in these declarations. The argument using strictly totally disconnected atlases, pro-étale equivalence relations and descent requires separate verification.

## 20. Integral seminormal extensions in positive characteristic

The [statement](LocalPerfectoid/Questions/Q20/TwentyQuestion.lean) allows **any** integral extension of the finite algebra satisfying Swan's square-cube condition. Every Swan seminormalization has these properties. Reducedness is deduced from that condition, and finiteness is only used to pass to the more general theorem on integral algebras. No injection of the finite algebra or reducedness of that algebra is assumed. The [theorem](LocalPerfectoid/Questions/Q20/TwentyMain.lean) holds at every prime for a complete Hausdorff perfectoid Tate base of characteristic $p$.

For each topologically nilpotent unit $w$, the [topology](LocalPerfectoid/Questions/Q20/TwentyTopology.lean) is specified on the extension itself using neighbourhoods $w^n T$, where $T$ is the integral closure of the power-bounded base ring. The localization assertion and existence of such $w$ are proved. The conclusion includes uniformity before completion and perfectoidness of the separated completion for this topology. The proof uses no ad hoc norm on the target. The result concerns the uniform completion alternative. The [general argument](notes/review/Problem20.md) for mixed characteristic remains outside this verification.

## 18. Traces in a tower

[TraceCriterion](LocalPerfectoid/Questions/Q18/EighteenTower.lean) uses only the rings of the levels and their transition maps. The right side has no reference to the completed ring. For a single sufficiently small parameter at one level and each bounded element at each later level it requires an integral element of prescribed trace after some further transition. The algebra in question is the actual monic polynomial quotient. Its [finite freeness and étaleness](LocalPerfectoid/Questions/Q18/EighteenEtale.lean) are proved separately.

The spectral version uses the original complete normed Tate rings with power-multiplicative norms. The completed union is specified by compatible isometries with dense union in a complete normed Tate ring receiving a map from a field. Uniformity of the limit follows in Lean. The alternative version starts directly with closed embeddings in a complete Hausdorff uniform Tate ring with $p$ invertible or zero. The construction of the tower of frames from a local system, and the distinction between this and a tower of vectors with a zero section, are in the [note](notes/Problem18.md). No statement about a geometric Sen operator follows from the formalization.

## 25. A bound for permuted components

[Permutation.lean](LocalPerfectoid/Questions/Q25/Permutation.lean) proves an equivalence assuming a uniform analytic presentation, the reduction data, a faithful map of the reduction to a product of fields generating each field by fractions, the normalization hypotheses and an injective compatible endomorphism of that product. If there are $c$ fields of $p$-rank at most $d$, the test is that the $cd$-th iterate takes every element of the product to a $p$-th power in the product. This includes nontrivial permutations. Constructing all the data from a general rigid dynamical system remains open in Lean.

## 30. A criterion on the actual stalk

The [derivation criterion](LocalPerfectoid/Questions/Q30/ThirtyDual.lean) concerns the stalk of Tau Ceti's structure presheaf at the point specified by a continuous map to a complete valued field. It constructs maps to dual numbers, and the proof passes through rational localization, completion and the stalk colimit. The conclusion concerns the stalk itself. The [new construction](notes/Problem30Stalk.md) gives explicit witnesses, proves strong noetherianity and computes the stalk by a cofinal family of rational localisations. The [coefficient field construction](LocalPerfectoid/Questions/Q30/Rational.lean) and [dense extension theorem](LocalPerfectoid/Questions/Q30/Dense.lean) verify the derivations on rational functions and their extension to analytic germs given the indicated estimates and density. Neither the required presentation of the proposed domain nor its strong noetherianity has been proved in Lean.

## 20. Collision approximation

[TwentyCollision.lean](LocalPerfectoid/Questions/Q20/TwentyCollision.lean) proves the finite-tuple approximation step for the difference ideals in Section 6 of the general argument. The ideal hypotheses are explicit. Their analytic proof and the subsequent perfectoidization argument are in the research note, so this lemma does not complete the mixed-characteristic Lean proof.
