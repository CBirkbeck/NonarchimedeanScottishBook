module

public import LocalPerfectoid.Shared.CompareChar

/-!
# Split extensions with nilpotent kernel elements and a finite dual family
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook

/-- A split surjection of topological rings with elementwise nilpotent kernel
and a dual family expressing the source as a continuous module summand of
a finite free module over the target. -/
structure SplitNil (R S ι : Type*) [CommRing R] [TopologicalSpace R]
    [CommRing S] [TopologicalSpace S] [Fintype ι] where
  inc : R →+* S
  proj : S →+* R
  ci : Continuous inc
  cp : Continuous proj
  left : ∀ x, proj (inc x) = x
  nil : ∀ y, IsNilpotent (y - inc (proj y))
  v : ι → S
  l : ι → S →+ R
  cl : ∀ i, Continuous (l i)
  lin : ∀ i x y, l i (inc x * y) = x * l i y
  expand : ∀ y, ∑ i, inc (l i y) * v i = y

end LocalPerfectoid.ScottishBook
