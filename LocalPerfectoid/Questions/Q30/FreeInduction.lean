module

public import LocalPerfectoid.Questions.Q30.FreeRoot
public import LocalPerfectoid.Questions.Q30.PairOperators
public import LocalPerfectoid.Questions.Q30.RangeCut
public import LocalPerfectoid.Questions.Q30.RangeGlobal
public import LocalPerfectoid.Questions.Q30.UniformStalk

/-!
# Removing free coordinates by global sections

The global linear witnesses in the uniform example are primitives of the
free derivations. If D is one such derivation and D z = 1, both D x and
x - z D x lie in its kernel. Each step preserves all previously imposed
kernel conditions. This avoids dividing by X in the chart and needs no
closedness of the additive subgroup under consideration.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc
variable {F : Type} [Field F] {t : ℝ}

/-- A primitive on the full annulus for the i-th free coordinate. -/
def primitive (F : Type) [Field F] (i : ℕ) : Piece F a b :=
  ⟨sectionZ i 0, by
    rw [chart_global]
    exact sectionZ_mem Paired.weights Paired.weights_le (fun i j n ↦ Paired.weights_letter i j n)
      (fun i j ↦ Paired.weights_odd i j (.initial 0)) i 0⟩

theorem freeRoot_primitive (ha : a ≤ t) (hb : t ≤ b) (i j : ℕ) :
    freeRoot t j (restrict ha le_rfl hb (primitive F i)) = if j = i then 1 else 0 := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  rw [freeRoot_entry, restrict_entry]
  change rootOp t j (Annulus.res ha le_rfl hb (entry (n + 1) (sectionZ i 0))) = _
  rw [succZ]
  have h : rootOp t j (Annulus.res ha le_rfl hb (V (F := F) i)) =
      if j = i then 1 else 0 := by
    rw [V, res_term]
    exact PairedLift.coord_root t i j
  have h1 : ((1 : Piece F t t).val) = C 1 := (map_one _).symm
  have h0 : ((0 : Piece F t t).val) = 0 := rfl
  by_cases hn : n = 0
  · rw [ite_eq_left hn, h]
    split
    · rw [h1, entry_C, ite_eq_left hn]
    rw [h0, map_zero]
  rw [ite_eq_right hn, map_zero, map_zero]
  split
  · rw [h1, entry_C, ite_eq_right hn]
  rw [h0, map_zero]

theorem freeRoot_eq_zero_iff (t : ℝ) (i : ℕ) (x : Piece F t t) :
    freeRoot t i x = 0 ↔ ∀ n, rootOp t i (entry n x.val) = 0 := by
  constructor
  · intro hx n
    rw [← freeRoot_mul_X, hx, Subring.coe_zero, zero_mul, map_zero]
  intro h
  apply Subtype.ext
  apply Disc.ext
  intro n
  rw [freeRoot_entry, h, Subring.coe_zero, map_zero]

variable [CharP F 2]

/-- Finite descending induction over the possible nonzero free derivatives. -/
theorem free_induction (ha : a ≤ t) (hb : t < b) (P : Piece F t t → Prop)
    (hzero : ∀ x, (∀ i, s i < t → freeRoot t i x = 0) → P x)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ (z : Piece F a b) x, P x → P (restrict ha le_rfl hb.le z * x))
    (x : Piece F t t) : P x := by
  suffices H : ∀ (E : Finset ℕ) (y : Piece F t t),
      (∀ j, s j < t → j ∉ E → freeRoot t j y = 0) → P y by
    exact H (finite_free hb).toFinset x fun _ hj hn ↦
      False.elim (hn ((finite_free hb).mem_toFinset.mpr hj))
  intro E
  induction E using Finset.induction_on with
  | empty => exact fun y hy ↦ hzero y fun j hj ↦ hy j hj (Finset.notMem_empty j)
  | @insert i E _ ih =>
    intro y hy
    let v := freeRoot t i y
    let z := restrict ha le_rfl hb.le (primitive F i)
    have hv (j : ℕ) (hj : s j < t) (hn : j ∉ E) : freeRoot t j v = 0 := by
      by_cases hji : j = i
      · subst j
        exact freeRoot_square t i y
      change freeRoot t j (freeRoot t i y) = 0
      rw [freeRoot_commute, hy j hj (by simp [hji, hn]), map_zero]
    have hw : P (y - z * v) := by
      apply ih
      intro j hj hn
      have hz : freeRoot t j z = if j = i then 1 else 0 := freeRoot_primitive ha hb.le i j
      rw [map_sub, freeRoot_rule, hv j hj hn, mul_zero, zero_add, hz]
      by_cases hji : j = i
      · rw [ite_eq_left hji, mul_one, hji]
        exact sub_self _
      rw [ite_eq_right hji, mul_zero, sub_zero, hy j hj (by simp [hji, hn])]
    exact sub_add_cancel y (z * v) ▸ hadd _ _ hw (hmul (primitive F i) v (ih v hv))

/-- No closure assumption on S. In particular the algebraic image of a
difference map can be used before establishing its strictness. -/
theorem free_subgroup_top (ha : a ≤ t) (hb : t < b) (S : AddSubgroup (Piece F t t))
    (hzero : ∀ x, (∀ i, s i < t → freeRoot t i x = 0) → x ∈ S)
    (hmul : ∀ (z : Piece F a b) x, x ∈ S → restrict ha le_rfl hb.le z * x ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro x _
  exact free_induction ha hb (· ∈ S) hzero (fun _ _ ↦ S.add_mem) hmul x

end ScottishThirty.Deformation.Range
end
