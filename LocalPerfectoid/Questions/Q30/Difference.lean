module

public import LocalPerfectoid.Questions.Q30.Scalar
public import LocalPerfectoid.Questions.Q30.Density
public import LocalPerfectoid.Questions.Q30.Overlap

/-! # Strict exactness on the constrained annulus at a rational cut -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii
variable {F : Type} [Field F] {l r t : ℝ} (p : ℕ) [CharP F p]

include p in
theorem one_step (ha : a ≤ l) (hb : r ≤ b) (hl : l ≤ t) (hr : t ≤ r)
    (htb : t < b) (ht : ∀ i, t ≠ s i) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ < 1 ∧
      ∀ y ∈ scalarTerms (F := F) (l := t) (r := t) p,
        ∃ x : piece F hl (hl.trans_lt htb), ∃ z : piece F hr htb,
          ‖x‖ ≤ M * ‖y‖ ∧ ‖z‖ ≤ M * ‖y‖ ∧
          let w := restrict hl le_rfl le_rfl htb x - restrict le_rfl le_rfl hr htb z
          ‖y - Ambient.coeff w.val ∅‖ ≤ δ * ‖y‖ ∧
          ∀ J ⊆ free htb, J ≠ ∅ → Ambient.coeff w.val J = 0 := by
  obtain ⟨H, N, hH, M, δ, hM, hδ, hδ', bounds⟩ := corrected_bounds htb ht
  refine ⟨M, δ, hM, hδ, hδ', ?_⟩
  rintro _ ⟨⟨d, m⟩, z, hz, rfl⟩
  have he : ‖(term (d, m) z : Fibre F t)‖ = Real.exp (t * m - d) := by
    rw [norm_term _ hz.ne_zero, W, max_self, wt, sub_eq_add_neg, add_comm]
  have hp := mul_nonneg hM.le (Real.exp_pos (t * m - d)).le
  obtain ⟨z, E, f, _, rfl⟩ := hz
  by_cases hm : 0 ≤ m
  · have hn : m < 0 → t ≤ l := fun h ↦ (hm.not_gt h).elim
    let x := corrected hl (hl.trans_lt htb) H N hH p z E f d m hn
    obtain ⟨hx, hx'⟩ := bounds p hl (hl.trans_lt htb) hl le_rfl z E f d m hn
      (fun _ hu hv ↦ by rw [ite_eq_left hm]; exact ⟨ha.trans hu, hv⟩)
    refine ⟨x, 0, ?_⟩
    rw [he, map_zero, sub_zero, norm_zero]
    refine ⟨hx, hp, hx', ?_⟩
    intro J hJ hne
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hi' : s i < t := by simpa [free] using hJ hi
    change ev hl le_rfl (Ambient.coeff x.val J) = 0
    unfold x
    rw [corrected_free _ _ _ _ _ _ _ _ _ _ _ _ hi hi', map_zero]
  have hn : m < 0 → t ≤ t := fun _ ↦ le_rfl
  let x := corrected hr htb H N hH p z E f d m hn
  obtain ⟨hx, hx'⟩ := bounds p hr htb le_rfl hr z E f d m hn
    (fun _ hu hv ↦ by rw [ite_eq_right hm]; exact ⟨hu, hv.trans hb⟩)
  refine ⟨0, -x, ?_⟩
  rw [he, map_zero, map_neg, zero_sub, neg_neg, norm_zero, norm_neg]
  refine ⟨hp, hx, hx', ?_⟩
  intro J hJ hne
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hi' : s i < t := by simpa [free] using hJ hi
  change ev le_rfl hr (Ambient.coeff x.val J) = 0
  unfold x
  rw [corrected_free _ _ _ _ _ _ _ _ _ _ _ _ hi hi', map_zero]

variable [NeZero p] [PerfectRing F p]

include p in
theorem difference (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    ∀ y : piece F (le_refl (q : ℝ)) (hr.trans_le hb), ∃ x z,
      restrict hl.le le_rfl le_rfl (hr.trans_le hb) x -
        restrict le_rfl le_rfl hr.le (hr.trans_le hb) z = y := by
  obtain ⟨hp, hq⟩ := rational_endpoints (scalar_dense (F := F) p) ha hb q hl hr
  obtain ⟨M, δ, hM, hδ, hδ', h⟩ := one_step (F := F) p ha hb hl.le hr.le (hr.trans_le hb)
    (fun i ↦ ((irrational_s i).ne_rat q).symm)
  exact Interval.difference_of_step hp hq (singleton_contraction _) hM hδ hδ'
    (scalarTerms p) (annulus_expansion p hδ hδ'.le) h

include p in
theorem rational_cut (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    Patching.Cut (restrict (F := F) le_rfl hl.le hr.le ((hl.trans hr).trans_le hb))
      (restrict hl.le hr.le le_rfl (hr.trans_le hb))
      (restrict hl.le le_rfl le_rfl (hr.trans_le hb))
      (restrict le_rfl le_rfl hr.le (hr.trans_le hb)) :=
  Interval.cut (compatible le_rfl hl.le hr.le ((hl.trans hr).trans_le hb))
    (compatible hl.le hr.le le_rfl (hr.trans_le hb))
    (compatible hl.le le_rfl le_rfl (hr.trans_le hb)) (compatible le_rfl le_rfl hr.le
      (hr.trans_le hb))
    (norm_cut hl.le hr.le) (cut_comm hl.le hr.le) (glue hl.le hr.le)
    (fun _ hi x y ↦ (equation_res le_rfl hl.le hr.le ((active _).mp hi) x y).mpr)
    (difference p ha hb q hl hr)

end ScottishThirty.Annulus
end
