module

public import LocalPerfectoid.Questions.Q25.GaussUnit

/-! # Generic orthonormal vectors yield a full residual family -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

local notation "𝕋" n : max K : max => IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
local notation "𝔽" n : max K : max => GaussFractionField (Fin n) K (fun _ ↦ 1)

variable {K A L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] [IsDomain A] (hA : IsAffinoidAlgebra K A)
    {n : ℕ} [Algebra (𝕋 n K) A] [IsScalarTower K (𝕋 n K) A]
    [Module.Finite (𝕋 n K) A] [FaithfulSMul (𝕋 n K) A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra (𝕋 n K) L] [IsScalarTower (𝕋 n K) A L]
    [Algebra (𝔽 n K) L] [IsScalarTower (𝕋 n K) (𝔽 n K) L]
    [Module.Finite (𝔽 n K) L]

local notation "T" => 𝕋 n K
local notation "F" => 𝔽 n K
local notation "ι" => algebraMap A L
local notation "φ" => algebraMap (𝕋 n K) A

include hA in
theorem unit_family (H : GaussStable K) :
    ∃ a : Fin (Module.finrank F L) → A, (∀ i, supSeminorm K (a i) = 1) ∧
      ∀ u : Fin (Module.finrank F L) → T, ∀ i, ‖u i‖ ≤
        supSeminorm K (∑ j, φ (u j) * a j) := by
  obtain ⟨z, hz, ho⟩ := H n L
  choose a ha c hc he using fun i ↦ unit_vector (n := n) hA (z i) (hz i)
  refine ⟨a, ha, fun u i ↦ ?_⟩
  have h := ho (fun j ↦ algebraMap T F (u j) * c j) i
  rw [norm_mul, hc, mul_one, norm_algebraMap_gaussFractionField] at h
  rw [← spectral_eq (L := L) (n := n) hA]
  simpa only [map_sum, map_mul, he, mul_assoc, ← IsScalarTower.algebraMap_apply T F L,
    ← IsScalarTower.algebraMap_apply T A L] using h

end ScottishTwentyFive.Eventual.Stable
end
