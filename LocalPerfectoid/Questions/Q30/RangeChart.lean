module
public import LocalPerfectoid.Questions.Q30.RangeLevel

/-!
# The uniform graph over a closed annulus

The conditions are imposed on every Gauss fibre where they are bounded.
The degree bound keeps track of the disc shifts also at the free indices.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc
variable {F : Type} [Field F] {l r t : ℝ}

abbrev Raw (F : Type) [Field F] (l r : ℝ) := Series (SectionRing F l r)

def atRadius (hl : l ≤ t) (hr : t ≤ r) (x : Raw F l r) (n : ℕ) : Fibre F t :=
  ev hl hr (entry n x)

theorem atRadius_cont (hl : l ≤ t) (hr : t ≤ r) (n : ℕ) :
    Continuous (fun x : Raw F l r ↦ atRadius hl hr x n) :=
  (ev_cont hl hr).comp
    (AddMonoidHomClass.continuous_of_bound (entry n) 1
      (fun x ↦ by rw [one_mul]; exact entry_bound n x))

theorem atRadius_mul (hl : l ≤ t) (hr : t ≤ r) (x y : Raw F l r) (n : ℕ) :
    atRadius hl hr (x * y) n = ∑ ij ∈ Finset.antidiagonal n,
      atRadius hl hr x ij.1 * atRadius hl hr y ij.2 := by
  simp only [atRadius, entry_mul, map_sum, map_mul]

def Test (t : ℝ) (x : ℕ → Fibre F t) : Prop :=
  (∀ n, Low (rootOp t) (n + 1) (x n)) ∧
    ∀ (i : ℕ) (hi : t ≤ s i), Along (rootOp t i) (δ i hi) (term (1, 0) 1) x

theorem test_mul (hl : l ≤ t) (hr : t ≤ r) {x y : Raw F l r}
    (hx : Test t (atRadius hl hr x)) (hy : Test t (atRadius hl hr y)) :
    Test t (atRadius hl hr (x * y)) := by
  constructor
  · intro n
    rw [atRadius_mul]
    apply Low.sum
    rintro ⟨a, b⟩ hab
    have he : a + b = n := Finset.mem_antidiagonal.mp hab
    subst n
    exact low_mul (rootOp_rule t) (hx.1 a) (hy.1 b)
  intro i hi
  apply along_mul (RingHom.id (Fibre F t)) _ _ _ _ _
    (atRadius hl hr x) (atRadius hl hr y) _ (atRadius_mul hl hr x y) (hx.2 i hi) (hy.2 i hi)
  · intro x y
    rw [rootOp_rule, mul_comm y]
    rfl
  · intro x y
    rw [δ_rule, mul_comm y]
    rfl

theorem test_mono (hl : l ≤ t) (hr : t ≤ r) (e : Exp) :
    Test t (atRadius (F := F) hl hr (C (term e 1))) := by
  have h (n i : ℕ) :
      rootOp t i (atRadius (F := F) hl hr (C (term e 1)) n) = 0 := by
    rw [atRadius, entry_C]
    split
    · rw [ev_term, rootOp_mono]
    simp
  constructor
  · intro n
    rw [Low]
    intro i
    rw [h]
    exact low_zero _ _
  intro i hi
  refine ⟨h _ _, fun n ↦ ?_⟩
  rw [h, atRadius, entry_C]
  split
  · rw [ev_term, δ_mono, mul_zero]
  simp

def chart (F : Type) [Field F] (l r : ℝ) : Subring (Raw F l r) where
  carrier := {x | ∀ t (hl : l ≤ t) (hr : t ≤ r), Test t (atRadius hl hr x)}
  zero_mem' := by
    intro t hl hr
    constructor
    · intro n
      rw [atRadius, map_zero, map_zero]
      exact low_zero _ _
    simp [Along, atRadius]
  one_mem' := by
    intro t hl hr
    simpa only [term_one, map_one] using test_mono (F := F) hl hr 0
  add_mem' := by
    intro x y hx hy t hl hr
    have h (n : ℕ) : atRadius hl hr (x + y) n = atRadius hl hr x n + atRadius hl hr y n := by
      simp only [atRadius, map_add]
    constructor
    · intro n
      rw [h]
      exact (hx t hl hr).1 n |>.add ((hy t hl hr).1 n)
    intro i hi
    obtain ⟨h₁, h₂⟩ := (hx t hl hr).2 i hi
    obtain ⟨h₃, h₄⟩ := (hy t hl hr).2 i hi
    simp only [Along, h, map_add, h₁, h₂, h₃, h₄, add_zero, mul_add, and_self, implies_true]
  neg_mem' := by
    intro x hx t hl hr
    have h (n : ℕ) : atRadius hl hr (-x) n = -atRadius hl hr x n := by
      simp only [atRadius, map_neg]
    constructor
    · intro n
      rw [h]
      exact ((hx t hl hr).1 n).neg
    intro i hi
    obtain ⟨h₁, h₂⟩ := (hx t hl hr).2 i hi
    simp only [Along, h, map_neg, h₁, h₂, neg_zero, mul_neg, and_self, implies_true]
  mul_mem' hx hy t hl hr := test_mul hl hr (hx t hl hr) (hy t hl hr)

abbrev Piece (F : Type) [Field F] (l r : ℝ) := ↥(chart F l r)

theorem chart_closed (F : Type) [Field F] (l r : ℝ) :
    IsClosed (chart F l r : Set (Raw F l r)) := by
  change IsClosed {x : Raw F l r | ∀ t (hl : l ≤ t) (hr : t ≤ r),
    Test t (atRadius hl hr x)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun hl ↦ isClosed_iInter fun hr ↦ ?_
  simp only [Test, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun n ↦ (closed_low (rootOp_cont (F := F) t) (n + 1)).preimage
      (atRadius_cont (F := F) hl hr n)
  refine isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ ?_
  simp only [Along, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ((rootOp_cont (F := F) t i).comp
    (atRadius_cont (F := F) hl hr 0)) continuous_const).inter
    (isClosed_iInter fun n ↦ isClosed_eq ((rootOp_cont (F := F) t i).comp
      (atRadius_cont (F := F) hl hr (n + 1)))
      (continuous_const.mul ((δ_cont (F := F) i hi).comp (atRadius_cont (F := F) hl hr n))))

instance : CompleteSpace (Piece F l r) := (chart_closed F l r).completeSpace_coe

end ScottishThirty.Deformation.Range
end
