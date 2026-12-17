module

public import LocalPerfectoid.Questions.Q36.Proper

/-! # Proper substitutions whose images miss arbitrarily large balls -/

@[expose] public section
noncomputable section
namespace ScottishBookTame
open Metric

variable {K : Type} [NormedField K] {t : K}

lemma isometric_norm {F : Type} [FunLike F K K] [RingHomClass F K K] (g : F) (hg : Isometry g)
    (x : K) : ‖g x‖ = ‖x‖ := by
  simpa using hg.dist_eq x 0

/-- Translate by a near best approximation and scale inside the image. -/
lemma rescale (g : K →+* K) (hg : Isometry g) (ht : 0 < ‖t‖)
    (h : 0 < infDist t (g.fieldRange : Set K)) {r : ℝ} (hr : 0 < r) (hrt : r < ‖t‖) :
    ∃ y : K, ‖y‖ = ‖t‖ ∧ ∀ z : K, r ≤ ‖y - g z‖ := by
  let d := infDist t (g.fieldRange : Set K)
  have hd : d < d * ‖t‖ / r := (lt_div_iff₀ hr).mpr (mul_lt_mul_of_pos_left hrt h)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (infDist_lt_iff (s := (g.fieldRange : Set K)) ⟨g 0, ⟨0, rfl⟩⟩).mp hd
  rw [dist_eq_norm] at hx
  have hl (w : K) : d ≤ ‖t - g w‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (s := (g.fieldRange : Set K)) ⟨w, rfl⟩
  have hpos := h.trans_le (hl x)
  let c := t / (t - g x)
  have hc : ‖g c‖ = ‖t‖ / ‖t - g x‖ := by rw [isometric_norm _ hg]; exact norm_div _ _
  have hcn : g c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ div_pos ht hpos : 0 < ‖g c‖)
  refine ⟨g c * (t - g x), by rw [norm_mul, hc, div_mul_cancel₀ _ hpos.ne'], ?_⟩
  intro z
  have he : g c * (t - g x) - g z = g c * (t - g (x + z / c)) := by
    rw [map_add, map_div₀ g z c, ← sub_sub, mul_sub _ (t - g x) _, mul_div_cancel₀ _ hcn]
  rw [he, norm_mul, hc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl _) (div_nonneg ht.le hpos.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm ‖t‖ d, mul_comm r]
  exact ((lt_div_iff₀ hr).mp hx).le

variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})

include p ht ht' hd in
/-- Any prescribed smaller radius is attained as a lower bound. -/
theorem distance_large {r : ℝ} (hr : 0 < r) (hrt : r < ‖t‖) :
    ∃ f : K →+* K, Isometry f ∧ ¬ Function.Surjective f ∧
      r ≤ infDist t (f.fieldRange : Set K) := by
  obtain ⟨g, hg, hn, hg'⟩ := proper_isometry p t ht ht' hd
  obtain ⟨y, hy, hz⟩ := rescale g hg ht ((pow_pos ht _).trans_le hg') hr hrt
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (hd y) r hr
  have hxt : ‖x‖ = ‖t‖ := by
    rw [dist_eq_norm] at hxy
    have h' : ‖y + -x‖ < max ‖y‖ ‖ - x‖ := by
      rw [← sub_eq_add_neg]
      exact (hxy.trans (hrt.trans_eq hy.symm)).trans_le (le_max_left _ _)
    have he := IsUltrametricDist.norm_eq_of_add_norm_lt_max h'
    rw [norm_neg] at he
    exact he.symm.trans hy
  obtain ⟨e, he, het⟩ := algebraic_isometry p t ht ht' hd hx hxt
  let f := e.symm.toRingHom.comp g
  have hei : Isometry e.symm := by
    intro a b
    rw [← he (e.symm a) (e.symm b), RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine ⟨f, hei.comp hg, ?_, ?_⟩
  · intro hf
    apply hn
    intro z
    obtain ⟨a, ha⟩ := hf (e.symm z)
    exact ⟨a, e.symm.injective ha⟩
  apply (le_infDist ⟨0, zero_mem _⟩).mpr
  rintro _ ⟨a, rfl⟩
  change r ≤ dist t (e.symm (g a))
  rw [← he.dist_eq, het, RingEquiv.apply_symm_apply]
  by_contra! h
  have h' := (IsUltrametricDist.dist_triangle_max y x (g a)).trans_lt (max_lt hxy h)
  rw [dist_eq_norm] at h'
  exact (hz a).not_gt h'

include p ht ht' hd in
theorem distance_supremum :
    IsLUB {r : ℝ | ∃ f : K →+* K, Isometry f ∧ ¬ Function.Surjective f ∧
      r = infDist t (f.fieldRange : Set K)} ‖t‖ := by
  constructor
  · rintro _ ⟨f, _, _, rfl⟩
    simpa using (infDist_le_dist_of_mem (x := t) (s := (f.fieldRange : Set K))
      (show (0 : K) ∈ (f.fieldRange : Set K) from zero_mem _))
  intro b hb
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt h ht)
  obtain ⟨f, hf, hn, he⟩ := distance_large p t ht ht' hd (lt_of_le_of_lt (le_max_right _ _) hr) hr'
  have hle : infDist t (f.fieldRange : Set K) ≤ b := hb ⟨f, hf, hn, rfl⟩
  exact (lt_of_le_of_lt (le_max_left b 0) hr).not_ge (he.trans hle)

end ScottishBookTame

namespace LocalPerfectoid.ScottishBook
open ScottishBookTame ScottishBookTame.Model

theorem problem36_supremum (p : ℕ) [Fact p.Prime] :
    IsLUB {r : ℝ | ∃ f : K p →+* K p, Isometry f ∧ ¬ Function.Surjective f ∧
      r = Metric.infDist (t p) (f.fieldRange : Set (K p))} ‖t p‖ :=
  distance_supremum p (t p) (t_pos p) (t_lt p) (Model.dense p)

end LocalPerfectoid.ScottishBook
end
