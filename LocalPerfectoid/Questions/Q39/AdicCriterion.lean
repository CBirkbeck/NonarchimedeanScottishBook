module

public import LocalPerfectoid.Questions.Q39.ComparisonTest

/-! # A test by simultaneous linear equations on a presentation subring -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
  Center Center.Fibre Center.Fibre.Tuple Inverse
open scoped Integral nonZeroDivisors

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {B : Type} [CommRing B] {R : Subring B} {π : R}
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] {P : PairOfDefinition B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) (hπ : IsPseudoUniformizer (π : B))
  (ho : IsOpen (R : Set B))

include hπ ho in
/-- A common scalar bound on the actual integral cohomology groups
is equivalent to elementwise vanishing on product refinements. -/
theorem adic_iff_point (j : ℕ) :
    (∀ k : Fin j, ∃ u : R, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H hR hP hs (k.val+1), u • z = 0) ↔ ∃ N : ℕ, PointTest π (π^N) j := by
  rw [common_power hπ ho (fun k : Fin j ↦ Integral.H hR hP hs (k.val+1))]
  apply exists_congr
  intro N
  cases j with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ i ↦ Fin.elim0 i,fun _ i ↦ Fin.elim0 i⟩
  | succ j => exact Thick.range_iff_point hR hP hs hπ ho N j

include hπ ho in
/-- A single full product and denominator one in both places.
This uses only equations over R on the right side. -/
theorem adic_iff_equations [IsCoherentRing R] (j : ℕ) :
    (∀ k : Fin j, ∃ u : R, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H hR hP hs (k.val+1), u • z = 0) ↔ ∃ N : ℕ, Equations π (π^N) j := by
  rw [adic_iff_point hR hP hs hπ ho j]
  exact exists_congr fun N ↦ (point_iff_one ..).trans (equations_iff ..).symm

include hπ ho in
theorem presentation_iff_equations {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [TopologicalSpace O] [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]
    [Algebra O R] {d : ℕ} (p : restrictedMvPowerSeriesCompletion d O →ₐ[O] R)
    (hp : Function.Surjective p) (ht : Submodule.torsionBy O R ϖ = ⊥) (j : ℕ) :
    (∀ k : Fin j, ∃ u : R, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H hR hP hs (k.val+1), u • z = 0) ↔ ∃ N : ℕ, Equations π (π^N) j := by
  have ha := isAdmissibleAlgebra_of_torsionBy_eq_bot ϖ p hp ht
  have := IsTopologicallyFinitePresentation.isCoherentRing ϖ ha.isTopologicallyFinitePresentation
  exact adic_iff_equations hR hP hs hπ ho j

end ScottishThirtyNine.Charts
end
