module
public import LocalPerfectoid.Questions.Q32.Laurent
import Mathlib.Tactic.FieldSimp
/-! # A simultaneous choice of all radii -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {I : Submodule ℚ ℝ}

def valueSpace (K : Type) [NontriviallyNormedField K] : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ a : K, Real.exp x = ‖a‖}

omit [IsUltrametricDist K] in
theorem clear {x : ℝ} (hx : x ∈ valueSpace K) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : K, Real.exp (n * x) = ‖a‖ := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨1, one_pos, a, by simpa using ha⟩
  | zero => exact ⟨1, one_pos, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, a ^ m * b ^ n, ?_⟩
    rw [Nat.cast_mul, show (n : ℝ) * m * (x + y) = (m : ℝ) * (n * x) + n * (m * y) by ring,
      Real.exp_add, Real.exp_natCast_mul m, Real.exp_natCast_mul n ((m : ℝ) * y), ha, hb, norm_mul,
      norm_pow, norm_pow]
  | smul q x _ hx =>
    obtain ⟨n, hn, a, ha⟩ := hx
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, a ^ q.num, ?_⟩
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Rat.smul_def, Nat.cast_mul, Rat.cast_def,
      show (q.den : ℝ) * n * (q.num / q.den * x) = (q.num : ℝ) * (n * x) by field_simp,
      Real.exp_intCast_mul, ha, norm_zpow]

omit [IsUltrametricDist K] in
theorem independent (h : Disjoint (valueSpace K) I) (i j : I) {a b : K} (ha : a ≠ 0)
    (he : ‖a‖ * Real.exp i.val = ‖b‖ * Real.exp j.val) : i = j := by
  have hv : i.val - j.val ∈ valueSpace K := by
    apply Submodule.subset_span
    refine ⟨b / a, ?_⟩
    rw [Real.exp_sub, norm_div, div_eq_div_iff (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr ha),
      mul_comm]
    exact he
  exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp h _ hv (I.sub_mem i.2 j.2)))

omit [IsUltrametricDist K] in
theorem represents (h : IsCompl (valueSpace K) I) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ (i : I) (a : K), r ^ n = ‖a‖ * Real.exp i.val := by
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
    (show Real.log r ∈ valueSpace K ⊔ I by rw [h.sup_eq_top]; trivial)
  obtain ⟨n, hn, a, ha⟩ := clear hx
  refine ⟨n, hn, ⟨n • y, I.nsmul_mem hy n⟩, a, ?_⟩
  change r ^ n = ‖a‖ * Real.exp (n • y)
  rw [nsmul_eq_mul, ← ha, ← Real.exp_add, ← mul_add, he, Real.exp_natCast_mul, Real.exp_log hr]

theorem divisible (n : ℕ) (hn : 0 < n) (i : I) : ∃ j : I, n • j = i := by
  refine ⟨(n : ℚ)⁻¹ • i, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity : (n : ℚ) ≠ 0),
    one_smul]

end ScottishThirtyTwo.Laurent
end
