module

public import LocalPerfectoid.Questions.Q30.Restriction

/-! # Differentiation at an inner Gauss radius
A bounded derivative on the residue field extends coefficientwise to
the completed two-endpoint annulus. No graph density is used. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace IsUltrametricDist
variable {k : Type} [Field k] {l r s : ℝ}

theorem term_zero (i : Exp) : (term i 0 : R k l r) = 0 := by
  unfold term mono
  rw [AddMonoidAlgebra.single_zero]
  exact Completion.coe_zero
theorem term_one : (term 0 1 : R k l r) = 1 := Completion.coe_one _
theorem term_const (i : Exp) (a : k) :
    (term i a : R k l r) = term i 1 * c l r a := by
  change _ = term i 1 * term 0 a
  rw [term_mul, add_zero, one_mul]

theorem const_norm {a : k} (ha : a ≠ 0) : ‖c l r a‖ = 1 := by
  change ‖(term 0 a : R k l r)‖ = 1
  simp [norm_term _ ha, W, wt]

theorem const_le (a : k) : ‖c l r a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  exact (const_norm ha).le

section Extended
variable {t : ℝ} (d : k →+ R k s t)

def dPoly : Poly k l r →+ R k s t :=
  (Finsupp.liftAddHom fun i : Exp ↦ (AddMonoidHom.mulLeft (term i 1)).comp d).comp
    (show Poly k l r →+ (Exp →₀ k) from ⟨⟨cf, rfl⟩, fun _ _ ↦ rfl⟩)

theorem dPoly_mono (i : Exp) (a : k) :
    dPoly d (mono i a : Poly k l r) = term i 1 * d a := by
  exact Finsupp.liftAddHom_apply_single
    (fun j : Exp ↦ (AddMonoidHom.mulLeft (term j 1)).comp d) i a

theorem dPoly_interval (hl : l ≤ s) (hst : s ≤ t) (hr : t ≤ r)
    (hb : ∀ a, ‖d a‖ ≤ 1) (x : Poly k l r) : ‖dPoly d x‖ ≤ ‖x‖ := by
  change ‖∑ i ∈ (cf x).support, term i 1 * d (cf x i)‖ ≤ _
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i hi
  refine (norm_mul_le_of_le le_rfl (hb _)).trans ?_
  rw [mul_one, norm_term _ one_ne_zero, W]
  exact (max_le (wt_le hl (hst.trans hr) _) (wt_le (hl.trans hst) hr _)).trans
    (term_le x _ (Finsupp.mem_support_iff.mp hi))

end Extended
variable (d : k →+ R k s s) (hl : l ≤ s) (hr : s ≤ r) (hb : ∀ a, ‖d a‖ ≤ 1)
include hl hr hb in
theorem dPoly_bound (x : Poly k l r) : ‖dPoly d x‖ ≤ ‖x‖ :=
  dPoly_interval d hl le_rfl hr hb x

include hl hr hb in
theorem dPoly_cont : Continuous (dPoly d : Poly k l r →+ _) :=
  AddMonoidHomClass.continuous_of_bound _ 1
    (fun x ↦ by rw [one_mul]; exact dPoly_bound d hl hr hb x)

def D (hl : l ≤ s) (hr : s ≤ r) (hb : ∀ a, ‖d a‖ ≤ 1) : R k l r →+ R k s s :=
  (dPoly d).extension (dPoly_cont d hl hr hb)

theorem D_cont : Continuous (D d hl hr hb) := AddMonoidHom.continuous_extension _ _

theorem D_coe (x : Poly k l r) : D d hl hr hb (↑x : R k l r) = dPoly d x :=
  AddMonoidHom.extension_coe _ _ x

theorem D_term (i : Exp) (a : k) : D d hl hr hb (term i a) = term i 1 * d a :=
  (D_coe d hl hr hb _).trans (dPoly_mono d i a)

theorem D_bound (x : R k l r) : ‖D d hl hr hb x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (D_cont d hl hr hb).norm continuous_norm) ?_
  intro y
  rw [D_coe, Completion.norm_coe]
  exact dPoly_bound d hl hr hb y

theorem poly_induction {P : Poly k l r → Prop} (x : Poly k l r) (hz : P 0)
    (ha : ∀ y z, P y → P z → P (y + z)) (hm : ∀ i a, P (mono i a)) : P x :=
  AddMonoidAlgebra.induction_linear (motive := P) (x : AddMonoidAlgebra k Exp) hz ha hm

theorem D_rule (hd : ∀ a b, d (a * b) = c s s a * d b + c s s b * d a)
    (x y : R k l r) : D d hl hr hb (x * y) =
      ev hl hr x * D d hl hr hb y + D d hl hr hb x * ev hl hr y := by
  have hd' := D_cont d hl hr hb
  have he := ev_cont (k := k) hl hr
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  induction a using poly_induction with
  | hz => simp
  | ha a a' h h' =>
    rw [Completion.coe_add, add_mul, map_add, h, h', map_add, map_add, add_mul, add_mul]
    ring
  | hm i a =>
    induction b using poly_induction with
    | hz => simp
    | ha b b' h h' =>
      rw [Completion.coe_add, mul_add, map_add, h, h', map_add, map_add, mul_add, mul_add]
      ring
    | hm j b =>
      change D d hl hr hb (term i a * term j b) =
        ev hl hr (term i a) * D d hl hr hb (term j b) +
          D d hl hr hb (term i a) * ev hl hr (term j b)
      have heq : (term i 1 : R k s s) * term j 1 = term (i + j) 1 := by
        rw [term_mul, one_mul]
      rw [term_mul, D_term, D_term, D_term, ev_term, ev_term, hd,
        term_const i a, term_const j b, ← heq]
      ring

end ScottishThirty.Annulus
end
