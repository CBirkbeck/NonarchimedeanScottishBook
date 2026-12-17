module

public import LocalPerfectoid.Questions.Q30.IntervalShift
public import LocalPerfectoid.Questions.Q30.ZeroOrder

/-!
# Bounded division by the generators of the zero section

Removing a free coordinate reduces the required order by one on its
coefficient and preserves it on the residual. The reduction is
contractive in both components.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc PairedLift
variable {F : Type} [Field F] {l r : ℝ} {n : ℕ}

theorem root_order (h : l ≤ r) (x : Piece F l r) (hx : x ∈ vanish F l r (n+1)) (i : ℕ) :
    intervalRoot h i x ∈ vanish F l r n := by
  intro k hk
  rw [intervalRoot_entry,hx (k+1) (Nat.succ_lt_succ hk),map_zero]

theorem residual_bound (h : l ≤ r) (x : Piece F l r) (i : Free l) :
    ‖x - epsilon r i * intervalRoot h i.val x‖ ≤ ‖x‖ :=
  Correction.norm_diff_le le_rfl
    ((norm_mul_le_of_le (epsilon_le r i) (intervalRoot_bound h i.val x)).trans (one_mul _).le)

variable [CharP F 2]

theorem residual_fixed (h : l ≤ r) (x : Piece F l r) (i j : Free l)
    (hj : j ≠ i → freeRoot l j.val (restrict le_rfl le_rfl h x) = 0) :
    freeRoot l j.val (restrict le_rfl le_rfl h (x - epsilon r i * intervalRoot h i.val x)) =
      0 := by
  have e := restrict_root le_rfl h i.val x
  rw [(restrict (F := F) le_rfl le_rfl h).map_sub x _,
    (restrict (F := F) le_rfl le_rfl h).map_mul (epsilon r i) _,
    e,(freeRoot (F := F) l j.val).map_sub,freeRoot_rule,epsilon_derivative]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl,freeRoot_square,mul_zero,mul_one,zero_add,sub_self]
  rw [ite_eq_right (show j.val ≠ i.val from fun h ↦ he (Subtype.ext h)),
    freeRoot_commute,hj he,map_zero,mul_zero,mul_zero,add_zero,sub_zero]

theorem bounded_expansion (hl : l < b) (h : l ≤ r) (x : Piece F l r)
    (hx : x ∈ vanish F l r (n+1)) : Represents hl n x := by
  classical
  let := finiteRoots hl
  suffices H : ∀ E : Finset (Free l), ∀ y : Piece F l r, y ∈ vanish F l r (n+1) →
      (∀ j : Free l, j ∉ E → freeRoot l j.val (restrict le_rfl le_rfl h y) = 0) →
        Represents hl n y from H Finset.univ x hx (by simp)
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro y hy hfix
    obtain ⟨w,rfl,hn⟩ := divide_fixed h y (hy 0 (by omega))
      (fun i hi ↦ hfix ⟨i,hi⟩ (Finset.notMem_empty _))
    exact represents_X hl w (vanish_X hy) hn
  | @insert i E _ ih =>
    intro y hy hfix
    have hw := root_order h y hy i.val
    apply represents_add hl y (some i) _ hw (intervalRoot_bound h _ y) (residual_bound h y i)
    refine ih _ ((vanish F l r (n+1)).sub_mem hy
      (vanish_succ _ _ (epsilon_zero i) hw)) ?_
    intro j hj
    exact residual_fixed h y i j fun hji ↦ hfix j (by simp [hji,hj])

theorem power_eq_vanish (hl : l < b) (h : l ≤ r) (n : ℕ) :
    RingHom.ker (zeroSection F l r) ^ n = vanish F l r n := by
  refine le_antisymm (power_le_vanish n) ?_
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
  | succ n ih =>
    rw [pow_succ']
    intro x hx
    let := finiteRoots hl
    obtain ⟨c,hc,he⟩ := bounded_expansion hl h x hx
    rw [hc]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (generator_zero i) (ih (he i).1)

theorem bounded_kernel (hl : l < b) (h : l ≤ r) (x : Piece F l r)
    (hx : zeroSection F l r x = 0) :
    let _ := finiteRoots hl
    ∃ c : Option (Free l) → Piece F l r, x = ∑ i, generator F l r i * c i ∧
      ∀ i, ‖c i‖ ≤ ‖x‖ := by
  let := finiteRoots hl
  have hv : x ∈ vanish F l r (0+1) := by
    intro k hk
    rw [show k = 0 by omega]
    exact hx
  obtain ⟨c,hc,hc'⟩ := bounded_expansion hl h x hv
  exact ⟨c,hc,fun i ↦ (hc' i).2⟩

end ScottishThirty.Deformation.Range
end
