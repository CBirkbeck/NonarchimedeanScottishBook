module

public import LocalPerfectoid.Questions.Q25.GaussLinear
public import LocalPerfectoid.Questions.Q25.GaussSpectral

/-! # Clearing denominators of spectral unit vectors without changing their norm -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

local notation "𝕋" n : max K : max => IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
local notation "𝔽" n : max K : max => GaussFractionField (Fin n) K (fun _ ↦ 1)

/-- Orthonormal bases of finite extensions for the spectral norm.
The spectral norm here can be nonmultiplicative. -/
def Orthonormal (F : Type) [NormedField F] : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [Module.Finite F L],
    ∃ z : Fin (Module.finrank F L) → L, (∀ i, spectralNorm F L (z i) = 1) ∧
      ∀ a : Fin (Module.finrank F L) → F, ∀ i, ‖a i‖ ≤
        spectralNorm F L (∑ j, algebraMap F L (a j) * z j)

/-- Stability input only for unit-radius, finite-variable Gauss fields. -/
def GaussStable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : Prop :=
  ∀ n : ℕ, Orthonormal (𝔽 n K)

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
theorem unit_vector (x : L) (hx : spectralNorm F L x = 1) :
    ∃ a : A, supSeminorm K a = 1 ∧ ∃ c : F, ‖c‖ = 1 ∧ ι a = algebraMap F L c * x := by
  obtain ⟨b, hb, y, hy⟩ := lift_fraction (R := 𝕋 n K) (S := A) x
  obtain ⟨u, hu, -⟩ := EqualChar.normalise (isAffinoidAlgebra_tate (K := K) (σ := Fin n)) b
    (by rw [supSeminorm_eq_norm]; exact norm_pos_iff.mpr hb)
  let c := algebraMap T F (u * b)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_algebraMap_gaussFractionField, ← supSeminorm_eq_norm]
    exact hu
  have he : ι (φ u * y) = algebraMap F L c * x := by
    unfold c
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply T A L,
      ← IsScalarTower.algebraMap_apply T F L, map_mul, mul_assoc]
  refine ⟨φ u * y, ?_, c, hc, he⟩
  rw [← spectral_eq (L := L) (n := n) hA, he, ← Algebra.smul_def,
    spectralNorm_smul c (Algebra.IsAlgebraic.isAlgebraic x), hx, mul_one]
  exact hc

end ScottishTwentyFive.Eventual.Stable
end
