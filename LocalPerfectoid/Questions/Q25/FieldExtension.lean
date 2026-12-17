module

public import LocalPerfectoid.Questions.Q25.PowerBasis

/-! # A finite extension of a perfectoid field is perfectoid

The proof uses an almost orthogonal basis. Its p-th powers are again
a basis, with enough control on the coefficients to approximate every
integral element at one fixed precision.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [FiniteDimensional K L] (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

/-- With a sufficiently good basis, scaling an integral element by a fixed
p-th power gives a linear combination of p-th powers with integral
coefficients. The scale loss is absorbed by the precision modulo p. -/
theorem approximate_extension {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank K L)
    (b : ι → L) (hb : ∀ i, ‖b i‖ ≤ 1) (δ : K) (hd : 0 < ‖δ‖) (he : ‖δ‖ < 1)
    (hδ : ‖(p : L)‖ < ‖δ‖ ^ p * ‖δ‖ ^ p)
    (hl : ∀ a : ι → K, ∀ i, ‖δ‖ * ‖a i‖ ≤ ‖∑ j, a j • b j‖)
    (x : L) (hx : ‖x‖ ≤ 1) : ∃ y : L, ‖x - y ^ p‖ ≤ ‖δ‖ ^ p := by
  have hδ' := hδ.trans_le (mul_le_of_le_one_right (pow_pos hd p).le
    (pow_le_one₀ hd.le he.le))
  have H := power_bound p b hb ‖δ‖ hd hδ' hl
  have hi : LinearIndependent K (fun i ↦ b i ^ p) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have h := H a i
    rw [ha, norm_zero] at h
    by_contra hn
    exact (mul_pos (pow_pos hd p) (norm_pos_iff.mpr hn)).not_ge h
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hi hι
  let a := B.equivFun (δ ^ p • x)
  have ha : ∑ i, a i • b i ^ p = δ ^ p • x := by
    simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank'] using
      B.sum_equivFun (δ ^ p • x)
  have hb' (i : ι) : ‖a i‖ ≤ 1 := by
    have h := H a i
    rw [ha, norm_smul, norm_pow] at h
    exact ((mul_le_mul_iff_right₀ (pow_pos hd p)).mp h).trans hx
  obtain ⟨c, _, hc⟩ := approximate_sum p b hb a hb'
  rw [ha] at hc
  refine ⟨δ⁻¹ • ∑ i, c i • b i, ?_⟩
  apply (mul_le_mul_iff_right₀ (pow_pos hd p)).mp
  rw [← norm_pow, ← norm_smul, smul_sub, ← smul_pow, smul_inv_smul₀ (norm_pos_iff.mp hd)]
  rw [norm_pow]
  exact hc.trans hδ.le

variable (K L) [CompleteSpace L]

include K in
/-- Finite extensions of perfectoid fields in both characteristics. -/
theorem perfectoid_extension : IsPerfectoidField p L := by
  let n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  have hpK : ‖(p : L)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K L), norm_algebraMap']
  obtain ⟨d, hd, hd', hdp⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
    (IsPerfectoidField.norm_natCast_lt_one p K) (n * (p + p))
  obtain ⟨c, hc, hc'⟩ := IsPerfectoidField.exists_one_lt_norm_lt p
    (K := K) (one_lt_inv₀ hd |>.mpr hd')
  obtain ⟨b, hb, hl⟩ := almost_orthogonal (E := L) c d hc hc' hd hd' n le_rfl
  let δ := d ^ n
  have hδ : 0 < ‖δ‖ := by unfold δ; rw [norm_pow]; exact pow_pos hd _
  have he : ‖δ‖ < 1 := by unfold δ; rw [norm_pow]; exact pow_lt_one₀ hd.le hd' hn.ne'
  have hsmall : ‖(p : L)‖ < ‖δ‖ ^ p * ‖δ‖ ^ p := by
    unfold δ
    rw [hpK, norm_pow, ← pow_add, ← pow_mul]
    exact hdp
  have hle := pow_le_one₀ hδ.le he.le (n := p)
  let w : powerBoundedSubring L :=
    ⟨algebraMap K L δ, mem_powerBoundedSubring.mpr
      (isPowerBounded_iff_norm_le_one.mpr (by rw [norm_algebraMap']; exact he.le))⟩
  have hw : ‖(w : L)‖ = ‖δ‖ := norm_algebraMap' _ _
  have hu : IsPseudoUniformizer (w : L) :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp (hw ▸ hδ), hw.trans_lt he⟩
  apply isPerfectoidField_iff_isPerfectoidTateRing.mpr
  refine IsPerfectoidTateRing.of_surjective w hu ?_ ?_
  · rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_natCast, Subring.coe_pow, norm_pow, hw]
    exact hsmall.le.trans (mul_le_of_le_one_right (pow_pos hδ p).le hle)
  intro x
  have hx := isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.property)
  obtain ⟨y, hy⟩ := approximate_extension p (Fintype.card_fin n) b hb δ hδ he hsmall
    (by unfold δ; rw [norm_pow]; exact hl) x hx
  have hy' : ‖y‖ ≤ 1 := by
    have h := (norm_add_le_max (x : L) (-((x : L) - y ^ p))).trans
      (max_le hx (by rw [norm_neg]; exact hy.trans hle))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_pow] at h
    exact le_of_not_gt (fun e ↦ (one_lt_pow₀ e hp.out.ne_zero).not_ge h)
  refine ⟨⟨y, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hy')⟩, ?_⟩
  rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_pow, norm_pow, hw]
  exact hy

end ScottishTwentyFive.Eventual
end
