module
public import LocalPerfectoid.Questions.Q25.KummerNorm

/-! # Detection of a best approximation by a projected Kummer equation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Function Finset IsUltrametricDist Metric Filter Topology

variable {E L : Type} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra E L]

/-- Solvability of a projected equation at each norm threshold. -/
def Solver (E : Type) [NontriviallyNormedField E] (p : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ‖(p : E)‖ ≤ α ^ (p - 1) → ∀ r : E, ‖r‖ ≤ α ^ p →
  ∃ b : E, ‖b‖ ≤ α ∧ ∀ a : E, ‖a‖ ≤ α →
    ‖a - b‖ ^ p ≤ max (‖(p : E)‖ * α ^ p) ‖r - (p : E) * b - a ^ p‖

theorem left_norm {x y : L} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have hu := norm_add_le_max (x - y) y
  rw [sub_add_cancel] at hu
  have hv := norm_sub x (x - y)
  rw [sub_sub_cancel] at hv
  exact le_antisymm (hv.trans (max_le le_rfl h.le)) ((le_max_iff.mp hu).resolve_left h.not_ge)

omit [IsUltrametricDist E] in
theorem map_norm (L : Type) [NontriviallyNormedField L] [NormedAlgebra E L] (x : E) :
    ‖algebraMap E L x‖ = ‖x‖ := by rw [norm_algebraMap, norm_one, mul_one]

theorem map_prime (E L : Type) [NontriviallyNormedField E] [NontriviallyNormedField L]
    [NormedAlgebra E L] (p : ℕ) : ‖(p : L)‖ = ‖(p : E)‖ := by
  simpa only [map_natCast] using map_norm L (p : E)

variable (p : ℕ) [hp : Fact p.Prime]
local notation "ι" => algebraMap E L
local notation "P" => ‖(p : L)‖

omit [IsUltrametricDist E] in
theorem detect (HS : Solver E p) {d α : ℝ}
    (hd : 0 < d) (hα : d < α) (hα' : α < 1)
    (hpd : P ≤ d ^ (p - 1)) (herr : P * α ^ 2 < d ^ p)
    (t : L) (ht : ‖t‖ = α) (r : E) (hr : ι r = (1 + t) ^ p - 1)
    (ha : ∀ R : ℝ, d < R → ∃ a : E, ‖t - ι a‖ < R) :
    ∃ b : E, ‖t - ι b‖ ≤ d := by
  have h₀ := hd.trans hα
  have hq : P ≤ α ^ (p - 1) := hpd.trans (pow_le_pow_left₀ hd.le hα.le _)
  have hl := linear_error p (ht.le.trans hα'.le)
  rw [ht, ← hr] at hl
  have hrr : ‖r‖ ≤ α ^ p := by
    rw [← map_norm L r, ← sub_add_cancel (ι r) (t ^ p + (p : L) * t)]
    apply (norm_add_le_max _ _).trans
    refine max_le (hl.trans (herr.le.trans (pow_le_pow_left₀ hd.le hα.le p))) ?_
    apply (norm_add_le_max _ _).trans
    rw [norm_pow, norm_mul, ht]
    exact max_le le_rfl ((mul_le_mul_of_nonneg_right hq h₀.le).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]))
  obtain ⟨b, hb, hs⟩ := HS α h₀ hα' (by rwa [← map_prime E L p]) r hrr
  refine ⟨b, le_of_not_gt fun hR ↦ ?_⟩
  let R := ‖t - ι b‖
  have hu : R ≤ α := (norm_sub _ _).trans (max_le ht.le (by rwa [map_norm]))
  have hR₀ : 0 < R := hd.trans hR
  obtain ⟨a, hρ⟩ := ha R hR
  have ham : ‖ι a‖ ≤ α := by
    rw [← sub_sub_cancel t (ι a)]
    exact (norm_sub _ _).trans (max_le ht.le (hρ.le.trans hu))
  have hab : ‖a - b‖ = R := by
    rw [← map_norm L (a - b), map_sub]
    apply left_norm (x := t - ι b)
    rwa [sub_sub_sub_cancel_right]
  have hs' := hs a (by rwa [map_norm] at ham)
  rw [hab, ← map_prime E L p, ← map_norm L (r - (p : E) * b - a ^ p), map_sub, map_sub, map_mul,
    map_natCast, map_pow] at hs'
  have hαp : P * α ^ p < R ^ p :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le hα'.le hp.out.two_le)
      (norm_nonneg _)).trans_lt herr).trans (pow_lt_pow_left₀ hR hd.le hp.out.ne_zero)
  apply hs'.not_gt
  refine max_lt hαp ?_
  rw [show ι r - (p : L) * ι b - ι a ^ p =
    (ι r - (t ^ p + (p : L) * t)) + ((p : L) * (t - ι b) + (t ^ p - ι a ^ p)) by ring]
  apply (norm_add_le_max _ _).trans_lt
  refine max_lt (hl.trans_lt (herr.trans (pow_lt_pow_left₀ hR hd.le hp.out.ne_zero))) ?_
  apply (norm_add_le_max _ _).trans_lt
  refine max_lt ?_ ?_
  · rw [norm_mul]
    have hp' := hp.out.one_lt
    exact (mul_lt_mul_of_pos_right
      (hpd.trans_lt (pow_lt_pow_left₀ hR hd.le (show p - 1 ≠ 0 by omega))) hR₀).trans_eq
        (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos])
  · have h := frob_sub p ht.le ham
    rw [norm_sub_rev] at h
    rw [← sub_add_cancel (t ^ p - ι a ^ p) ((t - ι a) ^ p)]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_pow]
    exact max_lt (h.trans_lt hαp) (pow_lt_pow_left₀ hρ (norm_nonneg _) hp.out.ne_zero)

end ScottishTwentyFive.Eventual.Stable.Kummer
end
