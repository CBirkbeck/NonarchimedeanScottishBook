module

public import LocalPerfectoid.Questions.Q02.GaussObstruction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Perfectoidness of the charts from their normalised Gauss monomials

The norm need only be power-multiplicative. In particular, a maximum
of endpoint Gauss norms is allowed. No roots of infinite sums are assumed.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

open IsUltrametricDist TauCeti.Huber TauCeti.Perfectoid

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {p : ℕ} {ι : Type*}

private theorem finite_roots (hp : p.Prime) (s : Finset ι) (z : ι → R)
    (h : ∀ i ∈ s, ∃ y : R, ‖y‖ ≤ 1 ∧ y ^ p = z i) :
    ∃ y : R, ‖y‖ ≤ 1 ∧ ‖(∑ i ∈ s, z i) - y ^ p‖ ≤ ‖(p : R)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [zero_pow hp.ne_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha, he⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hb'⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    refine ⟨a + b, (norm_add_le_max _ _).trans (max_le ha hb), ?_⟩
    rw [Finset.sum_insert hi, ← he]
    apply triangle (y := a ^ p + b ^ p)
    · rwa [add_sub_add_left_eq_sub]
    · rw [norm_sub_rev]
      exact (binomial hp ha hb).trans ((mul_le_of_le_one_right (by positivity) hb).trans
        (mul_le_of_le_one_right (norm_nonneg _) ha))

variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] [NormedAlgebra K R]

/-- It suffices that each of the normalised monomials has some p-th root
in the ring. The roots are automatically integral. -/
theorem GaussFamily.approx_root (hp : p.Prime)
    (hR : IsPowMul (norm : R → ℝ)) (hn : 0 < ‖(p : R)‖)
    {z : ι → R} (hz : GaussFamily K z) (hnorm : ∀ i, ‖z i‖ ≤ 1)
    (hroot : ∀ i, ∃ y : R, y ^ p = z i) {x : R} (hx : ‖x‖ ≤ 1) :
    ∃ y : R, ‖y‖ ≤ 1 ∧ ‖x - y ^ p‖ ≤ ‖(p : R)‖ := by
  obtain ⟨s, a, ha, he⟩ := hz x _ hn
  have H (i) (hi : i ∈ s) : ∃ y : R, ‖y‖ ≤ 1 ∧ y ^ p = a i • z i := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a i) hp.pos
    obtain ⟨b, hb⟩ := hroot i
    have hy : (c • b) ^ p = a i • z i := by rw [smul_pow, hc, hb]
    refine ⟨c • b, ?_, hy⟩
    have hle : ‖c • b‖ ^ p ≤ 1 := by
      rw [← hR _ hp.pos, hy, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm i)).trans ((ha i hi).trans hx)
    exact le_of_not_gt fun h ↦ hle.not_gt (one_lt_pow₀ h hp.ne_zero)
  obtain ⟨y, hy, hy'⟩ := finite_roots hp s (fun i ↦ a i • z i) H
  exact ⟨y, hy, triangle he hy'⟩

/-- Perfectoidness in the original topology. The field K supplies both the
coefficient roots and the pseudouniformiser whose p-th power is p. -/
theorem GaussFamily.perfectoid [CompleteSpace R] [IsTateRing R] [Fact p.Prime]
    (hR : IsPowMul (norm : R → ℝ)) (hn : 0 < ‖(p : K)‖) (hs : ‖(p : K)‖ < 1)
    {z : ι → R} (hz : GaussFamily K z) (hnorm : ∀ i, ‖z i‖ ≤ 1)
    (hroot : ∀ i, ∃ y : R, y ^ p = z i) : IsPerfectoidTateRing p R := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) hp.pos
  have hc0 : c ≠ 0 := by
    intro he
    rw [← hc, he, zero_pow hp.ne_zero, norm_zero] at hn
    exact lt_irrefl _ hn
  have hcn : ‖c‖ < 1 := by
    rw [← hc, norm_pow] at hs
    exact lt_of_not_ge fun h ↦ hs.not_ge (one_le_pow₀ h)
  let π := algebraMap K R c
  have hπ : IsPseudoUniformizer π :=
    IsPseudoUniformizer.of_norm_lt_one ((isUnit_iff_ne_zero.mpr hc0).map _)
      (by rwa [show π = algebraMap K R c from rfl, norm_algebraMap'])
  have _ := IsUniform.of_isPowMul hπ hR
  let S := powerBoundedSubring R
  have ball (x : R) : x ∈ S ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hπ.isPowerBounded_iff_norm_le_one hR)
  let t : S := ⟨π, (ball _).mpr (by dsimp [π]; rw [norm_algebraMap']; exact hcn.le)⟩
  have ht : t ^ p = (p : S) := by
    apply Subtype.ext
    change (algebraMap K R c) ^ p = (p : R)
    rw [← map_pow, hc, map_natCast]
  apply IsPerfectoidTateRing.of_surjective t hπ (dvd_of_eq ht)
  intro x
  have hpn : ‖(p : R)‖ = ‖(p : K)‖ := by rw [← map_natCast (algebraMap K R), norm_algebraMap']
  obtain ⟨y, hy, he⟩ := hz.approx_root hp hR (by rwa [hpn]) hnorm hroot ((ball _).mp x.property)
  let d := (p : K)⁻¹ • (x.val - y ^ p)
  have hd : d ∈ S := by
    rw [ball]
    dsimp [d]
    rw [norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ hn).mpr (by rw [mul_one, ← hpn]; exact he)
  refine ⟨⟨y, (ball y).mpr hy⟩, ⟨⟨d, hd⟩, ?_⟩⟩
  rw [ht]
  apply Subtype.ext
  change x.val - y ^ p = (p : R) * d
  rw [← map_natCast (algebraMap K R), ← Algebra.smul_def]
  exact (smul_inv_smul₀ (norm_pos_iff.mp hn) _).symm

end ScottishBook.Question02.Carry
end
