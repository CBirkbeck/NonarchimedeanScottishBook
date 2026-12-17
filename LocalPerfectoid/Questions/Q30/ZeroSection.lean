module

public import LocalPerfectoid.Questions.Q30.PairPatching

/-!
# Generators on the zero section of an interval

Once a threshold lies strictly to the left, its shifted root is a unit
multiple of X in the ambient disc. It need not be divisible by X inside
the horizontal chart. The derivatives on the left fibre distinguish
these additional generators.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc PairedLift
variable {F : Type} [Field F] {l r t : ℝ}

def zeroSection (F : Type) [Field F] (l r : ℝ) : Piece F l r →+* SectionRing F l r where
  toFun x := entry 0 x.val
  map_zero' := map_zero _
  map_one' := by
    change entry 0 (1 : Raw F l r) = 1
    rw [← map_one C,entry_C,ite_eq_left rfl]
  map_add' x y := map_add _ x.val y.val
  map_mul' x y := entry_zero_mul x.val y.val

theorem root_X_mem (i : ℕ) (hi : s i < l) :
    C (coord l r i) * X ∈ chart F l r := by
  intro t hl hr
  have h (n : ℕ) : atRadius hl hr (C (coord (F := F) l r i) * X) n =
      if n = 1 then coord t t i else 0 := by
    cases n <;> simp [atRadius,coord,apply_ite (ev hl hr),ev_c]
  constructor
  · intro n
    rw [h]
    split
    · subst n
      rw [Low]
      intro j
      rw [coord_root]
      split
      · rw [Low]
        intro k
        rw [← term_one,rootOp_mono]
        exact low_zero _ _
      exact low_zero _ _
    exact low_zero _ _
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact hi.not_ge (hl.trans hj)
  have hz (n : ℕ) : rootOp t j (atRadius hl hr (C (coord (F := F) l r i) * X) n) = 0 := by
    rw [h]
    split
    · exact (coord_root t i j).trans (ite_eq_right hn)
    exact map_zero _
  refine ⟨hz 0,fun n ↦ ?_⟩
  rw [hz,h]
  split <;> simp [coord_δ]

abbrev Free (l : ℝ) := {i : ℕ // s i < l}

def epsilon (r : ℝ) (i : Free l) : Piece F l r :=
  ⟨C (coord l r i.val) * X,root_X_mem i.val i.property⟩

theorem epsilon_le (r : ℝ) (i : Free l) : ‖epsilon (F := F) r i‖ ≤ 1 := by
  change ‖C (coord (F := F) l r i.val) * X‖ ≤ 1
  refine (norm_mul_le _ _).trans ?_
  rw [norm_X,norm_one,mul_one,norm_C]
  exact const_le _

theorem epsilon_zero (i : Free l) : zeroSection F l r (epsilon r i) = 0 :=
  entry_zero_mul_X _

theorem epsilon_derivative (hl : l ≤ t) (hr : t ≤ r) (i : Free l) (j : ℕ) :
    freeRoot t j (restrict hl le_rfl hr (epsilon (F := F) r i)) =
      if j = i.val then 1 else 0 := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  rw [freeRoot_entry,restrict_entry]
  change rootOp t j (ev hl hr (entry (n+1) (C (coord l r i.val) * X))) = _
  rw [entry_mul_X,entry_C]
  have h1 : ((1 : Piece F t t).val) = C 1 := (map_one _).symm
  have h0 : ((0 : Piece F t t).val) = 0 := rfl
  have hc : ev hl hr (coord (F := F) l r i.val) = coord t t i.val := ev_c _ _ _
  by_cases hn : n = 0
  · rw [ite_eq_left hn,hc,coord_root]
    split
    · rw [h1,entry_C,ite_eq_left hn]
    rw [h0,map_zero]
  rw [ite_eq_right hn,map_zero,map_zero]
  split
  · rw [h1,entry_C,ite_eq_right hn]
  rw [h0,map_zero]

def generator (F : Type) [Field F] (l r : ℝ) : Option (Free l) → Piece F l r
  | none => variableX F l r
  | some i => epsilon r i

theorem generator_zero (i : Option (Free l)) :
    zeroSection F l r (generator F l r i) = 0 := by
  cases i with
  | none =>
    change entry 0 (X : Raw F l r) = 0
    simp
  | some i => exact epsilon_zero i

end ScottishThirty.Deformation.Range
end
