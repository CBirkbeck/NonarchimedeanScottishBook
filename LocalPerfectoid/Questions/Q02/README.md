# Problem 2. Is perfectoidness local?

Let $(A,A^+)$ be a complete Tate Huber pair such that $\mathrm{Spa}(A,A^+)$ is a perfectoid space for some prime $p$. Is $A$ perfectoid?

## The answer

| Hypothesis on $A$ | Characteristic $p$ | Mixed characteristic |
| --- | --- | --- |
| Uniform | No | No |
| Sheafy, or stably uniform | Yes | **No** |

The counterexamples exist for every prime $p$, including $p=2$. Those in mixed characteristic are algebras over $\mathbf C_p$. With no hypothesis on $A$ the answer was already known to be no, by Buzzard–Verberkmoes, Proposition 13.

- **Stably uniform, mixed characteristic.** There is a complete stably uniform Tate domain $A$ over $\mathbf C_p$ such that $\mathrm{Spa}(A,A^\circ)$ is a perfectoid space, but $A$ is not perfectoid. It is covered by the two rational subsets $|u|\le1$ and $|u|\ge1$ for some $u\in A$, and the two completed rational localizations are perfectoid.
- **Uniform.** There are complete uniform Tate domains with a finite rational cover whose completed localizations are perfectoid, but which are not perfectoid. They are neither sheafy nor stably uniform, so $\mathrm{Spa}(A,A^\circ)$ is not an adic space. [SCOPE.md](../../../SCOPE.md) explains how to attach a perfectoid space to such a pair.
- **Sheafy, characteristic $p$.** The $p$-th roots on the members of the cover are unique, so they agree on overlaps and glue. This is due to Buzzard–Verberkmoes and Kedlaya–Liu.
- **Sheafy versus stably uniform.** Suppose $(A,A^+)$ has a finite rational cover with perfectoid completed localizations. Then it is sheafy if and only if $A$ is stably uniform (Kedlaya–Liu, *Foundations*, Remark 2.8.11).

Two further positive results are in the literature and are not formalized here: the case where the tilt of $\mathrm{Spa}(A,A^+)$ is affinoid perfectoid (Kedlaya–Liu, *Imperfect period rings*, Proposition 3.4.10), and the case of an affinoid subdomain of an affinoid perfectoid space (Kedlaya, 2020).

## Statements and proofs

[Challenge.lean](Challenge.lean) states every case. [Solution.lean](Solution.lean) proves them.

| Statement | Proof in `Solution.lean` | Main source |
| --- | --- | --- |
| `SheafyCharP` | `sheafyCharP` | [AdicFibreAtlas.lean](../../Shared/AdicFibreAtlas.lean) |
| `StablyUniformMixed` | `stablyUniformMixed` | [PerfectoidSpace.lean](PerfectoidSpace.lean), [Sheafy.lean](Sheafy.lean) |
| `UniformCharP` | `uniformCharP` | [Shared/Solution.lean](../../Shared/Solution.lean), [Descent.lean](../../Shared/Descent.lean) |
| `UniformMixed` | `uniformMixed` | [MixedGluing.lean](MixedGluing.lean), [MixedBase.lean](../../Shared/MixedBase.lean) |
| `SheafyIffStablyUniform` | `sheafyIffStablyUniform` | [LocalUniformity.lean](LocalUniformity.lean) |
| `Statement` (all five) | `solution` | |

The stably uniform example exists over every complete algebraically closed nonarchimedean field of characteristic zero with $|p|<1$; this is `perfectoid_space_over` in [PerfectoidSpace.lean](PerfectoidSpace.lean).

## The stably uniform example

Glue functions on a disc and an annulus in a coordinate $u$ along the circle $|u|=1$, after adjoining countably many unit coordinates and changing the identification of these coordinates on the circle. The change is chosen so that

- every function on the circle is a difference of functions on the disc and the annulus, so that $0\to A\to B\oplus C\to D\to0$ is exact, but
- the corresponding map of tilts $B^\flat\oplus C^\flat\to D^\flat$ is not surjective, so $A$ is not perfectoid.

Where to read the proof:

- the paper, Section 3, gives a complete proof using tilting;
- [Problem2Sheafy.md](../../../notes/Problem2Sheafy.md) gives more detail, and determines the best constant for lifting functions on the circle;
- [Problem2Lean.md](../../../notes/Problem2Lean.md) follows the formal proof, which shows directly that Frobenius is not surjective on $A^\circ/p$.

The main steps of the formal proof:

| Step | Files |
| --- | --- |
| The disc, the circle and the coordinates | [Disc](Disc.lean), [GaussCharts](GaussCharts.lean), [MonomialTowers](MonomialTowers.lean) |
| The change of unit coordinates | [Twist](Twist.lean), [DeepEstimate](DeepEstimate.lean), [Triangular](Triangular.lean) |
| The annulus | [AnnulusRing](AnnulusRing.lean), [Generation](Generation.lean), [LastIndex](LastIndex.lean) |
| Lifting functions on the circle | [BoundedLift](BoundedLift.lean), [SignedChange](SignedChange.lean) |
| Frobenius is not surjective on $A^\circ/p$ | [SecondRoot](SecondRoot.lean), [DeepObstruction](DeepObstruction.lean), [DeepCriterion](DeepCriterion.lean) |
| The rational localizations at $\lvert u\rvert\le1$ and $\lvert u\rvert\ge1$ | [LaurentRecovery](LaurentRecovery.lean), [Endpoints](Endpoints.lean) |
| Stable uniformity | [Iterate](Iterate.lean), [StableSquare](StableSquare.lean) |

## Further results

- [StableSquare.lean](StableSquare.lean): if $0\to A\to B\oplus C\to D\to0$ is exact for a commutative square of complete Tate rings with $B$, $C$, $D$ perfectoid, then $A$ is stably uniform and sheafy.
- [CechCriterion.lean](CechCriterion.lean): a condition on the constant in the open mapping theorem for the Čech complex under which $A$ is perfectoid.
- [Research.md](Research.md): comparison with the literature and with each comment on the problem.

## Build

```bash
lake build +LocalPerfectoid.Questions.Q02.Solution:elabArts
```

[All forty questions](../README.md) · [Comparison of the statements with the problem list](../../../STATEMENTS.md) · [Problem 2 on Kedlaya's list](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_2)
