module

public import LocalPerfectoid.Questions.Q30.FreeOperator
public import LocalPerfectoid.Questions.Q30.RangeChart

/-!
# The free-coordinate derivations of a singleton chart

A root derivative lowers the degree in roots by one. Consequently its
coefficientwise application is divisible by X, and the quotient preserves
all the paired equations. This construction works even at a constrained
index, where the quotient is prescribed by the horizontal derivative.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc Filter Topology
variable {F : Type} [Field F] {t : ℝ}

theorem mem_singleton_chart (x : Raw F t t) :
    x ∈ chart F t t ↔ Test t (fun n ↦ entry n x) := by
  have e : atRadius (t := t) le_rfl le_rfl x = fun n ↦ entry n x :=
    funext fun _ ↦ ev_self _
  constructor
  · intro h
    rw [← e]
    exact h t le_rfl le_rfl
  · intro h u hu hu'
    obtain rfl := le_antisymm hu hu'
    rw [e]
    exact h

theorem Test.root_zero {x : ℕ → Fibre F t} (h : Test t x) (i : ℕ) :
    rootOp t i (x 0) = 0 := by
  have k := h.1 0
  rw [Low] at k
  exact k i

theorem Test.shift {x : ℕ → Fibre F t} (h : Test t x) (i : ℕ) :
    Test t (fun n ↦ rootOp t i (x (n + 1))) := by
  constructor
  · intro n
    have k := h.1 (n + 1)
    rw [Low] at k
    exact k i
  intro j hj
  have he (n : ℕ) : rootOp t j (rootOp t i (x (n + 1))) =
      term (1, 0) 1 * δ j hj (rootOp t i (x n)) := by
    rw [rootOp_commute t j i, (h.2 j hj).2 n, rootOp_rule, rootOp_mono, mul_zero, add_zero, commute]
  refine ⟨?_, fun n ↦ he (n + 1)⟩
  rw [he, h.root_zero, map_zero, mul_zero]

def shiftedRoot (t : ℝ) (i : ℕ) (x : Raw F t t) : Raw F t t :=
  Patching.Restricted.ofCoeff (fun μ ↦ rootOp t i (entry (μ 0 + 1) x)) (by
    have e : Function.Injective (fun μ : Fin 1 →₀ ℕ ↦ μ 0) :=
      (Finsupp.uniqueEquiv (0 : Fin 1)).injective
    have ht := (entry_null x).comp (tendsto_add_atTop_nat 1)
    rw [← Nat.cofinite_eq_atTop] at ht
    have h := ((rootOp_cont t i).tendsto 0).comp (ht.comp e.tendsto_cofinite)
    rw [map_zero] at h
    exact h)

theorem entry_shiftedRoot (t : ℝ) (i : ℕ) (x : Raw F t t) (n : ℕ) :
    entry n (shiftedRoot t i x) = rootOp t i (entry (n + 1) x) := by
  change rootOp t i (entry ((Finsupp.single (0 : Fin 1) n) 0 + 1) x) = _
  rw [Finsupp.single_eq_same]

def freeRoot (t : ℝ) (i : ℕ) : Piece F t t →+ Piece F t t where
  toFun x := ⟨shiftedRoot t i x.val, (mem_singleton_chart _).mpr (by
    simp only [entry_shiftedRoot]
    exact ((mem_singleton_chart _).mp x.property).shift i)⟩
  map_zero' := by
    apply Subtype.ext
    change shiftedRoot t i (0 : Raw F t t) = 0
    apply Disc.ext
    intro n
    simp [entry_shiftedRoot]
  map_add' x y := by
    apply Subtype.ext
    change shiftedRoot t i (x.val + y.val) = shiftedRoot t i x.val + shiftedRoot t i y.val
    apply Disc.ext
    intro n
    simp only [entry_shiftedRoot, map_add]

theorem freeRoot_entry (t : ℝ) (i : ℕ) (x : Piece F t t) (n : ℕ) :
    entry n (freeRoot t i x).val = rootOp t i (entry (n + 1) x.val) :=
  entry_shiftedRoot t i x.val n

theorem freeRoot_bound (t : ℝ) (i : ℕ) (x : Piece F t t) : ‖freeRoot t i x‖ ≤ ‖x‖ := by
  change ‖(freeRoot t i x).val‖ ≤ ‖x.val‖
  apply Disc.norm_le
  intro n
  rw [freeRoot_entry]
  exact (show ‖rootOp t i (entry (n + 1) x.val)‖ ≤ ‖entry (n + 1) x.val‖ from
    D_bound _ _ _ _ _).trans (entry_bound _ _)

theorem freeRoot_cont (t : ℝ) (i : ℕ) : Continuous (freeRoot (F := F) t i) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact freeRoot_bound t i x

theorem freeRoot_mul_X (t : ℝ) (i : ℕ) (x : Piece F t t) (n : ℕ) :
    entry n ((freeRoot t i x).val * X) = rootOp t i (entry n x.val) := by
  cases n with
  | zero =>
    rw [entry_zero_mul_X]
    exact (((mem_singleton_chart _).mp x.property).root_zero i).symm
  | succ n => rw [entry_mul_X, freeRoot_entry]

theorem freeRoot_rule (t : ℝ) (i : ℕ) (x y : Piece F t t) :
    freeRoot t i (x * y) = x * freeRoot t i y + y * freeRoot t i x := by
  apply Subtype.ext
  change (freeRoot t i (x * y)).val = x.val * (freeRoot t i y).val + y.val * (freeRoot t i x).val
  apply Disc.ext
  intro n
  rw [freeRoot_entry, ← entry_mul_X n (x.val * _ + y.val * _), add_mul, mul_assoc, mul_assoc,
    mul_comm y.val, map_add]
  change rootOp t i (entry (n + 1) (x.val * y.val)) = _
  rw [entry_mul, entry_mul _ x.val, entry_mul _ _ y.val]
  simp only [map_sum, rootOp_rule, freeRoot_mul_X, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem freeRoot_commute (t : ℝ) (i j : ℕ) (x : Piece F t t) :
    freeRoot t i (freeRoot t j x) = freeRoot t j (freeRoot t i x) := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  simp only [freeRoot_entry]
  exact rootOp_commute _ _ _ _

theorem freeRoot_square [CharP F 2] (t : ℝ) (i : ℕ) (x : Piece F t t) :
    freeRoot t i (freeRoot t i x) = 0 := by
  apply Subtype.ext
  change (freeRoot t i (freeRoot t i x)).val = 0
  apply Disc.ext
  intro n
  rw [freeRoot_entry, freeRoot_entry, rootOp_square, map_zero]

end ScottishThirty.Deformation.Range
end
