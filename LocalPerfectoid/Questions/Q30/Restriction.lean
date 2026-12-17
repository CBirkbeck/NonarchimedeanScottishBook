module

public import LocalPerfectoid.Questions.Q30.Annulus

/-! # Faithful restriction to a Gauss radius -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace IsUltrametricDist

variable {k : Type} [Field k] {l r s : ℝ}

def evalPoly (s : ℝ) : Poly k l r →+* Poly k s s := RingHom.id _

theorem eval_le (hl : l ≤ s) (hr : s ≤ r) (x : Poly k l r) :
    ‖evalPoly s x‖ ≤ ‖x‖ := by
  apply size_le (nonneg x)
  intro i hi
  rw [W, max_self]
  exact (wt_le hl hr _).trans (term_le _ _ hi)

theorem eval_cont (hl : l ≤ s) (hr : s ≤ r) :
    Continuous (evalPoly s : Poly k l r →+* _) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x ↦ by rw [one_mul]; exact eval_le hl hr x)

def ev (hl : l ≤ s) (hr : s ≤ r) : R k l r →+* R k s s :=
  Completion.mapRingHom (evalPoly s) (eval_cont hl hr)

theorem ev_coe (hl : l ≤ s) (hr : s ≤ r) (x : Poly k l r) :
    ev hl hr (↑x : R k l r) = ↑(evalPoly s x) := Completion.mapRingHom_coe _ _

theorem ev_term (hl : l ≤ s) (hr : s ≤ r) (i : Exp) (a : k) :
    ev hl hr (term i a : R k l r) = term i a := ev_coe hl hr _

theorem ev_cont (hl : l ≤ s) (hr : s ≤ r) : Continuous (ev (k := k) hl hr) :=
  Completion.continuous_map

theorem ev_le (hl : l ≤ s) (hr : s ≤ r) (x : R k l r) : ‖ev hl hr x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (ev_cont hl hr).norm continuous_norm) ?_
  intro y
  rw [ev_coe, Completion.norm_coe, Completion.norm_coe]
  exact eval_le hl hr y

theorem detecting {x : R k l r} (hx : x ≠ 0) :
    ∃ y : Poly k l r, ∃ i, cf y i ≠ 0 ∧ ‖x‖ = W l r i ∧
      ‖x - (↑y : R k l r)‖ < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x ‖x‖ hp
  change dist x (↑y : R k l r) < ‖x‖ at hy
  rw [dist_eq_norm] at hy
  have hn : ‖x‖ = ‖(↑y : R k l r)‖ := by
    simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
      (x := x) (y := -(↑y : R k l r)) (by
        rw [norm_neg, ← sub_eq_add_neg]; exact hy.trans_le (le_max_left ..))
  rw [Completion.norm_coe] at hn
  rcases attains y with h | ⟨i, hi, h⟩
  · exact False.elim (hp.ne' (hn.trans h))
  exact ⟨y, i, hi, hn.trans h, hy⟩

/-- A maximizing index in one approximant persists in every sufficiently
close approximant. Its nonzero coefficient is detected at *any* radius. -/
theorem ev_inj (hl : l ≤ s) (hr : s ≤ r) : Function.Injective (ev (k := k) hl hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨y, i, hi, e, hy⟩ := detecting hn
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x (W s s i) (positive ..)
  change dist x (↑z : R k l r) < W s s i at hz
  rw [dist_eq_norm] at hz
  have hz' : ‖(evalPoly s z)‖ < W s s i := by
    have h := (ev_le hl hr _).trans_lt hz
    rwa [map_sub, hx, zero_sub, norm_neg, ev_coe, Completion.norm_coe] at h
  have hzi : cf z i = 0 := by
    by_contra h
    exact hz'.not_ge (term_le _ _ h)
  have hle : W s s i ≤ ‖x‖ := by rw [e, W, max_self]; exact wt_le hl hr i
  have h := (norm_add_le_max _ _).trans_lt (max_lt hy (show
      ‖(↑z : R k l r) - x‖ < ‖x‖ by rw [norm_sub_rev]; exact hz.trans_le hle))
  rw [add_comm, sub_add_sub_cancel, ← Completion.coe_sub, Completion.norm_coe, e] at h
  apply h.not_ge
  apply term_le
  change cf z i - cf y i ≠ 0
  simpa [hzi] using hi

theorem endpoints (hlr : l ≤ r) (x : R k l r) :
    ‖x‖ = max ‖ev le_rfl hlr x‖ ‖ev hlr le_rfl x‖ := by
  apply le_antisymm _ (max_le (ev_le ..) (ev_le ..))
  refine Completion.induction_on x (isClosed_le continuous_norm
    ((ev_cont le_rfl hlr).norm.max (ev_cont hlr le_rfl).norm)) ?_
  intro y
  rw [ev_coe, ev_coe, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
  apply size_le ((norm_nonneg _).trans (le_max_left ..))
  intro i hi
  have h (s : ℝ) : wt s i ≤ ‖evalPoly s y‖ := by
    change _ ≤ size (evalPoly s y)
    simpa only [W, max_self] using (term_le (evalPoly s y) i hi)
  exact max_le_max (h l) (h r)

end ScottishThirty.Annulus
end
