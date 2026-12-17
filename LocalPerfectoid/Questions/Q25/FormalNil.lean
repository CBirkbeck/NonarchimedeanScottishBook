module

public import LocalPerfectoid.Questions.Q25.InitialIdeal

/-! # A dynamical replacement for radicality of the initial ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A)

local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "σ" => f.powerBoundedMap hA hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

/-- A single iterate takes the nilpotent special-fibre classes to zero. -/
def Kills (k : ℕ) : Prop :=
  ∀ x : T°, r (φ x) = 0 → ∃ y : T°, ‖(y : T)‖ < 1 ∧ (σ ^ k) (φ x) = φ y

include hπ in
/-- Preservation of the integral model follows automatically by scaling
a minimum lift of the image. -/
theorem preserves {k : ℕ} (hk : Kills hA π f k) (x : T°) :
    ∃ y : T°, (σ ^ k) (φ x) = φ y := by
  let a := (σ ^ k) (φ x)
  obtain ⟨y, c, hy, hc, hmin⟩ := minimal_lift π hπ (a : A)
  suffices h : ‖y‖ ≤ 1 from
    ⟨⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one h)⟩,
      Subtype.ext (by rw [AlgHom.coe_powerBoundedMap]; exact hy.symm)⟩
  by_contra! hn
  have hc' : 1 < ‖c‖ := hn.trans_eq hc.symm
  have hc0 := norm_pos_iff.mp (zero_lt_one.trans hc')
  have hv : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc'
  let d : 𝒪[K] := ⟨c⁻¹, Valued.integer.mem_iff_norm_le_one.mpr hv.le⟩
  let u := φ (Disc.constant d)
  have hu : (u : A) = algebraMap K A c⁻¹ := by
    unfold u
    rw [AlgHom.coe_powerBoundedMap, Disc.constant_coe, π.commutes]
  have hfix : σ u = u := Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, hu, f.commutes])
  have hnil : r u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_topologicallyNilpotentIdeal.mpr (by
      rw [hu]
      exact ((isPseudoUniformizer_iff_norm_lt_one.mpr ⟨inv_ne_zero hc0, hv⟩).map
        (continuous_algebraMap K A)).isTopologicallyNilpotent))
  obtain ⟨z, hz, he⟩ := hk (Disc.constant d * x) (by rw [map_mul, map_mul, hnil, zero_mul])
  have hfix' : (σ ^ k) u = u := by rw [RingHom.coe_pow, iterate_fixed hfix]
  rw [map_mul, map_mul, hfix'] at he
  have he' : π (z : T) = c⁻¹ • (a : A) := by
    rw [Algebra.smul_def, ← hu, ← Subring.coe_mul, show u * a = φ z from he,
      AlgHom.coe_powerBoundedMap]
  have hle := hmin (c • (z : T)) (by rw [map_smul, he', smul_inv_smul₀ hc0])
  rw [norm_smul, ← hc] at hle
  exact (mul_lt_of_lt_one_right (zero_lt_one.trans hc') hz).not_ge hle

include hπ in
theorem preserves_iterate {k : ℕ} (hk : Kills hA π f k) (m : ℕ) (x : T°) :
    ∃ y : T°, (σ ^ (m * k)) (φ x) = φ y := by
  induction m with
  | zero => exact ⟨x, by rw [zero_mul, pow_zero]; rfl⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    rw [Nat.succ_mul, add_comm, pow_add]
    change ∃ z : T°, (σ ^ k) ((σ ^ (m * k)) (φ x)) = φ z
    rw [hy]
    exact preserves hA π hπ f hk y

end ScottishTwentyFive.Eventual.Formal
end
