module

public import LocalPerfectoid.Shared.PerfectPolyCompletion
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Evaluating the completed Gauss algebra on bounded monomials -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra UniformSpace
open LocalPerfectoid.PerfectPoly
open scoped Pointwise

attribute [local instance] intAlg away uniformSpace isUniformAddGroup isTopologicalRing isTateRing

variable {A B M : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [AddCommMonoid M]
    (f : A →+* B) (hf : Continuous f)
    (h : Multiplicative M →* B) (hh : ∀ m, IsPowerBounded (h m))

omit [IsUniformAddGroup A] [IsUniformAddGroup B] in
include hf hh in
theorem continuous_evaluation [IsUniform A] :
    Continuous (liftNCRingHom f h (fun _ _ ↦ Commute.all _ _)) := by
  classical
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  obtain ⟨P, hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp
    (inferInstance : IsUniform B)
  have hb := hπ.hasBasis_nhds_zero P
  rw [hP] at hb
  apply continuous_of_continuousAt_zero (liftNCRingHom f h _)
  rw [ContinuousAt, map_zero]
  apply ((hasBasis A M).tendsto_iff hb).mpr
  intro n _
  refine ⟨f ⁻¹' (π ^ n • (powerBoundedSubring B : Set B)), ?_, fun x hx ↦ ?_⟩
  · exact hf.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hb.mem_of_mem trivial)
  · have he (m : M) : ∃ b ∈ powerBoundedSubring B, π ^ n * b = f (x.coeff m) := hx m
    choose b hm he' using he
    refine ⟨∑ m ∈ x.coeff.support, b m * h (.ofAdd m),
      (powerBoundedSubring B).sum_mem (fun m _ ↦
        (powerBoundedSubring B).mul_mem (hm m) (mem_powerBoundedSubring.mpr (hh _))), ?_⟩
    change π ^ n * _ = _
    conv_rhs => rw [← sum_coeff_single x]
    simp only [Finsupp.sum, map_sum, liftNCRingHom_single, Finset.mul_sum, ← mul_assoc, he']

variable [CompleteSpace B] [T2Space B]

omit [IsUniformAddGroup A] in
include hf hh in
/-- The source only needs to be uniform. The target is complete and Hausdorff. -/
theorem evaluation [IsUniform A] :
    ∃ g : Completion A[M] →+* B, Continuous g ∧
      (∀ a : A, g (↑(single (0 : M) a) : Completion A[M]) = f a) ∧
      ∀ m : M, g (↑(single m (1 : A)) : Completion A[M]) = h (.ofAdd m) := by
  let φ := liftNCRingHom f h (fun _ _ ↦ Commute.all _ _)
  have hc := continuous_evaluation f hf h hh
  refine ⟨Completion.extensionHom φ hc, Completion.continuous_extension, ?_, ?_⟩
  · intro a
    rw [Completion.extensionHom_coe]
    simp [φ]
  · intro m
    rw [Completion.extensionHom_coe]
    simp [φ]

include hf hh in
theorem evaluation_perfectoid [CompleteSpace A] [T2Space A] (p : ℕ) [Fact p.Prime]
    [IsPerfectoidTateRing p A] :
    ∃ g : Completion A[M] →+* B, Continuous g ∧
      (∀ a : A, g (↑(single (0 : M) a) : Completion A[M]) = f a) ∧
      ∀ m : M, g (↑(single m (1 : A)) : Completion A[M]) = h (.ofAdd m) := by
  have := IsPerfectoidTateRing.isUniform (R := A) p
  exact evaluation f hf h hh

end ScottishTwenty.Image
end
