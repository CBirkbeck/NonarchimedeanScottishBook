module

public import LocalPerfectoid.Questions.Q30.PairDensity
public import LocalPerfectoid.Questions.Q30.PairError
public import LocalPerfectoid.Questions.Q30.RangeGlobal

/-!
# Lifting a coefficient up to a strict error

The overlap elements with no free root variables form an additive subgroup.
The norm estimate for the difference map is first established on this
subgroup. Terms of either Laurent sign have lifts in the appropriate side.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc IsUltrametricDist
variable {F : Type} [Field F] {l r t : ℝ}

abbrev Sides (F : Type) [Field F] (l t r : ℝ) := Piece F l t × Piece F t r

def difference (hl : l ≤ t) (hr : t ≤ r) : Sides F l t r →+ Piece F t t :=
  ((restrict hl le_rfl le_rfl).toAddMonoidHom.comp (AddMonoidHom.fst _ _)) -
    ((restrict le_rfl le_rfl hr).toAddMonoidHom.comp (AddMonoidHom.snd _ _))

theorem difference_cont (hl : l ≤ t) (hr : t ≤ r) : Continuous (difference (F := F) hl hr) :=
  ((restrict_cont hl le_rfl le_rfl).comp continuous_fst).sub
    ((restrict_cont le_rfl le_rfl hr).comp continuous_snd)

def fixed (F : Type) [Field F] (t : ℝ) : AddSubgroup (Piece F t t) where
  carrier := {x | ∀ i, s i < t → ∀ n, rootOp t i (entry n x.val) = 0}
  zero_mem' := by intro i _ n; simp
  add_mem' := by
    intro x y hx hy i hi n
    rw [Subring.coe_add, map_add, map_add, hx i hi, hy i hi, add_zero]
  neg_mem' := by
    intro x hx i hi n
    rw [Subring.coe_neg, map_neg, map_neg, hx i hi, neg_zero]

def Δ (hl : l ≤ t) (hr : t ≤ r) : Sides F l t r →+ Raw F t t :=
  (chart F t t).subtype.toAddMonoidHom.comp (difference hl hr)

variable (S : Shifts t)

def Approx (hl : l ≤ t) (hr : t ≤ r) (M : ℝ) (x : Raw F t t) : Prop :=
  ∃ y : Sides F l t r, difference hl hr y ∈ fixed F t ∧
    ‖y‖ ≤ S.bound * M ∧ ‖x - Δ hl hr y‖ ≤ rate S F * M

theorem norm_raw {e : Exp} {z : Residue F} (h : (term e z : Fibre F t) ≠ 0) :
    ‖(term e z : Fibre F t)‖ = Real.exp (t * e.2 - e.1) := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [term_const, map_zero, mul_zero] at h
    exact h rfl
  rw [norm_term e hz, Annulus.W, max_self, wt, sub_eq_neg_add]

private theorem lift_left [CharP F 2] (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r)
    (z : Residue F) (hz : Passive z) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) (hm : 0 ≤ m) :
    Approx S hl hr (Real.exp (t * m - d)) (C (raw (t := t) z E f d m)) := by
  let y : Piece F l t := ⟨packet S f m z E d l t,
    packet_mem S f m z hz E d (fun h ↦ (h.not_ge hm).elim)⟩
  refine ⟨(y, 0), ?_, ?_, ?_⟩
  · intro i hi n
    change rootOp t i (entry n (restrict hl le_rfl le_rfl y - restrict le_rfl le_rfl hr 0).val) = 0
    rw [map_zero, sub_zero]
    exact packet_free S f m z hz E d hl le_rfl i hi n
  · rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact packet_bound S f m z E d hl fun u hu hu' ↦
      by rw [ite_eq_left hm]; exact ⟨ha.trans hu, hu'⟩
  · change ‖_ - (restrict hl le_rfl le_rfl y - restrict le_rfl le_rfl hr 0).val‖ ≤ _
    rw [map_zero, sub_zero]
    exact full_error S f m z E d hl le_rfl

private theorem lift_right [CharP F 2] (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (z : Residue F) (hz : Passive z) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) (hm : ¬ 0 ≤ m) :
    Approx S hl hr (Real.exp (t * m - d)) (C (raw (t := t) z E f d m)) := by
  let y : Piece F t r := ⟨packet S f m z E d t r,
    packet_mem S f m z hz E d (fun _ ↦ le_rfl)⟩
  refine ⟨(0, -y), ?_, ?_, ?_⟩
  · intro i hi n
    change rootOp t i (entry n (restrict hl le_rfl le_rfl 0 - restrict le_rfl le_rfl hr (-y)).val) =
      0
    rw [map_zero, map_neg, zero_sub, neg_neg]
    exact packet_free S f m z hz E d le_rfl hr i hi n
  · rw [Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
    exact packet_bound S f m z E d hr fun u hu hu' ↦
      by rw [ite_eq_right hm]; exact ⟨hu, hu'.trans hb⟩
  · change ‖_ - (restrict hl le_rfl le_rfl 0 - restrict le_rfl le_rfl hr (-y)).val‖ ≤ _
    rw [map_zero, map_neg, zero_sub, neg_neg]
    exact full_error S f m z E d le_rfl hr

theorem lift_term [CharP F 2] (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (x : Fibre F t) (hx : x ∈ terms F t) : Approx S hl hr ‖x‖ (C x) := by
  by_cases h : x = 0
  · subst x
    exact ⟨0, by rw [map_zero]; exact (fixed F t).zero_mem, by simp, by simp⟩
  obtain ⟨⟨d, m⟩, v, hv, rfl⟩ := hx
  obtain ⟨z, E, f, hz, rfl⟩ := hv
  rw [norm_raw h]
  by_cases hm : 0 ≤ m
  · exact lift_left S ha hl hr z hz E f d m hm
  exact lift_right S hl hr hb z hz E f d m hm

end ScottishThirty.Deformation.Range.PairedLift
end
