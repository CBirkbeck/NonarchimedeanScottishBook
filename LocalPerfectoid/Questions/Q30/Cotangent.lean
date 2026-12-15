module
public import LocalPerfectoid.Questions.Q30.ThirtyConstruction
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dimension.Basic

/-! # Detecting independent cotangent vectors by derivations

The target field may be larger than the residue field. Lift a relation
to the maximal ideal and apply each derivation to its value in the square.
-/

@[expose] public section
namespace ScottishThirty
open IsLocalRing Cardinal

variable {S K : Type*} [CommRing S] [IsLocalRing S] [Field K]

theorem cotangent_independent {ι : Type*} [DecidableEq ι] (ρ : S →+* K)
    (d : ι → S →+ K) (hd : ∀ i x y, d i (x * y) = ρ x * d i y + ρ y * d i x)
    (z : ι → S) (hρ : ∀ x, ρ x = 0 ↔ x ∈ maximalIdeal S) (hz : ∀ i, ρ (z i) = 0)
    (hdz : ∀ i j, d i (z j) = if i = j then 1 else 0) :
    LinearIndependent (ResidueField S) (fun i ↦
      toCotangentSpace S ⟨z i, (hρ _).mp (hz i)⟩) := by
  let v : ι → maximalIdeal S := fun i ↦ ⟨z i, (hρ _).mp (hz i)⟩
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  choose a ha using fun j ↦ (residue_surjective (R := S)) (c j)
  have he : toCotangentSpace S (∑ j ∈ s, a j • v j) = 0 := by
    simp only [map_sum, map_smulₛₗ, ha]
    exact hc
  rw [toCotangentSpace_apply, Ideal.toCotangent_eq_zero, pow_two] at he
  have hsq : ∀ y ∈ maximalIdeal S * maximalIdeal S, d i y = 0 := by
    intro y hy
    refine Submodule.mul_induction_on hy (fun b hb b' hb' ↦ ?_) (fun b b' h h' ↦ ?_)
    · rw [hd, (hρ _).mpr hb, (hρ _).mpr hb', zero_mul, zero_mul, add_zero]
    · rw [map_add, h, h', add_zero]
  have H := hsq _ he
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul, v,
    map_sum, hd, hz, zero_mul, add_zero, hdz] at H
  rw [← ha i, residue_eq_zero_iff, ← hρ]
  simpa [hi] using H

/-- A sequence of dual coordinate germs forces infinite dimension over
the actual residue field of the local ring. -/
theorem aleph0_le_cotangentRank (ρ : S →+* K)
    (d : ℕ → S →+ K) (hd : ∀ i x y, d i (x * y) = ρ x * d i y + ρ y * d i x)
    (z : ℕ → S) (hρ : ∀ x, ρ x = 0 ↔ x ∈ maximalIdeal S) (hz : ∀ i, ρ (z i) = 0)
    (hdz : ∀ i j, d i (z j) = if i = j then 1 else 0) :
    ℵ₀ ≤ Module.rank (ResidueField S) (CotangentSpace S) :=
  (cotangent_independent ρ d hd z hρ hz hdz).aleph0_le_rank

end ScottishThirty
