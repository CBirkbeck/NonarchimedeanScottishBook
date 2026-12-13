# Lean coverage of the Nonarchimedean Scottish Book

**13 December 2026.** Use this page together with the [theorem index](../README.md#theorems), [axiom audit](../Audit.lean) and [original questions](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The categories describe what this checkout proves. A missing formalisation can have a known mathematical solution. In particular, the counterexamples for 14 and 15 do not constitute claims of priority.

## Questions with further formal work

| Problem | Checked in this project | What would complete or extend the result |
| --- | --- | --- |
| 2 | Uniform examples with perfectoid completed rational charts, in both characteristics. Positive descent for sheafy presentations in characteristic $p$. | Distinguish the perfectoid rational cover, the associated sheafified space and a genuinely sheafy presentation. See [the convention](../SCOPE.md). Mixed-characteristic descent for sheafy presentations is separate. |
| 11 | Failure of the classical open-immersion test after extending scalars in a separated Laurent atlas. | Compare the [atlas formulation](Problem11Lean.md) with a general category of rigid analytic spaces. |
| 16 | [Support ideals, descent of locally profinite spaces and a strict separation](review/Problem16Advance.md) for the topological quotient criteria. | Formalise the passage from a diamond atlas to the equalizer and verify the two universal properties of the glued examples. |
| 18 | The [trace test](Problem18.md) is an equivalence for spectral towers with the specified isometric presentations. | Construct the tower of frames from an arbitrary local system and compare the topologies on its limit. Parameterising vectors instead changes the problem because of the zero section. |
| 19 | The [Laurent overlap](Problem19.md) gives surjectivity of the Čech differential for every Huber ring. | Compare the Čech complexes for refinements by rational covers, prove higher acyclicity, and prove effective descent of finite projectives. |
| 20 | Integral Swan-seminormal algebras in characteristic $p$ and over [absolutely integrally closed bases](review/Problem20Improved.md). For [nonsplit equations](review/Problem20Descent.md), Lean now checks the conductor argument, recovery on collision fibres and conditional descent. | Prove the [one-equation approximation](review/Problem20Lattice.md) for arbitrary perfectoid rings. Construct and verify the splitting covers and auxiliary algebras needed by the descent theorem. |
| 21 | The [finite étale tower](Problem21.md) refutes the ring implication at every prime. No perfectoid open atlas exists for its presentation-limit pre-adic space. The earlier example is stably uniform. | Prove sheafiness of the specific completed tower, starting with descent of finite rational covers and comparison of the localisations. Distinguish the pre-adic space from its sheafification. |
| 25 | [Gauss field and ordinary residue tests](Problem25Boundary.md) on polydiscs. The field-degree bound and simultaneous normalization argument work with reducible special fibres under the stated presentation hypotheses. | Verify the construction of these data for arbitrary strict affinoids, the Shilov-point argument for local density, finite base change and descent. For other rigid spaces see [formal models and curves](Problem25Models.md) and the [local criterion](Problem25.md). |
| 30 | [Gluing modulo one element and estimates for rational charts](review/Problem30Advance.md) complement the obstruction by continuous derivations. | Build the [constrained algebras](review/Problem30Ordinary.md), prove the scalar estimates and local Weierstrass step, identify the actual stalk and verify the graded calculation. |
| 39 | The [denominator calculations](review/Problem39Denominators.md) and finite-refinement criterion are in Lean. | Formalise the [blowup comparison](review/Problem39Modules.md) with integral cohomology, and the homotopy comparing choices of product generators. |

## Entries still lacking a dedicated Lean solution here

| Problem | Starting point |
| --- | --- |
| 13 | Gabber’s construction in the [comments on 13](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_13). Verify the two specialisations and the simultaneous obstruction to a common perfectoid subfield. |
| 27 | The [comment on 27](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_27) points to unbounded integral cohomology for a reduced nonseminormal affinoid. A hypothesis of seminormality would change the question. |
| 29 | Formalise [Gabber’s example](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_29), including flatness before adjoining the variable and contraction of the height-one prime afterwards. |
| 31 | [Zavyalov, Theorem 3.5](https://arxiv.org/abs/2102.02776) addresses strong rigid-noetherianity of a ring of definition. Preserve the open-complement hypothesis in the Lean target. |
| 33 | Compare the $(p,[x])$-adic topology with [Liu’s treatment of Witt vectors](https://arxiv.org/abs/2411.03573). The comparison must include the non-analytic locus. |
| 38 | In the [examples on 38](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_38), the embedding of the tilted subfield matters. One route uses the cyclotomic tower and Ax–Sen–Tate. |

## Remaining entries and scope

The [theorem index](../README.md#theorems) gives entry points for **1, 3–10, 12, 14, 15, 17, 22–24, 26, 28, 32, 34–37 and 40**. Problem 7 is a [separate pinned project](../Problem7/README.md). The [statement review](../STATEMENTS.md) explains the conventions in the earlier work.

* [14](Problem14.md) allows infinite residue degree. The example does not treat a totally ramified variant.
* [15](Problem15.md) has a negative answer as a universal assertion. The proof gives a whole rank-one class and a concrete example at every prime. It does not classify all valuation groups.
* [32](../README.md#problem-32) uses quotients of Tate algebras with unit polyradii.
* For 34 and 40, the [fibre convention](AdicFibresLean.md) uses a categorical pullback over the completed residue field with its valuation ring. The identity tower in 40 addresses the general assertion. It leaves the additional geometry of multiplication towers on abelian varieties aside.
