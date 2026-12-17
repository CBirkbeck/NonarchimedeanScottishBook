# Problem 27 — Unbounded integral cohomology

[The question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_27) has a negative answer even with Gabber’s seminormality hypothesis. Over every complete nontrivially valued nonarchimedean field, the [solution](Solution.lean) gives a complete reduced Swan-seminormal stably uniform Tate algebra $A$. On $\operatorname{Spa}(A,A^\circ)$, each class in $H^1(\mathcal O^+)$ is killed by some power of every pseudo-uniformizer. No element of $A^\circ$ invertible in $A$ kills the entire group.

The [challenge](Challenge.lean) specifies the scalar action on ordinary derived sheaf cohomology through multiplication on every open. It uses the maximal plus ring and allows every pair of definition. The example is nonnoetherian.

* [Mayer–Vietoris](Boundary.lean) and [integral sections](Cohomology.lean) give the [two-open congruence](Approximation.lean) for an annihilator.
* The [pair of discs](Pair.lean) has a [Gauss norm obstruction](PairBound.lean) controlled by the separation of two marked points. [Subdomain reducedness](PairReduced.lean) proves [stable uniformity](PairStable.lean).
* [Sequences converging to a scalar](Seq.lean) retain [seminormality](Swan.lean) and [stable uniformity](Stable.lean). Taking separations tending to zero [combines the obstructions](Data.lean) in the same algebra.
* [Unbounded.lean](Unbounded.lean) treats arbitrary units in the analytic ring lying in the plus ring. [Integral.lean](Integral.lean) also proves the elementwise assertion.

[Proof and scope](../../../notes/Problem27.md) · [All questions](../README.md)
