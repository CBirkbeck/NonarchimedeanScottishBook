module

public import LocalPerfectoid.Questions.Q30.PairOperators

/-!
# Separating active words from odd root letters

Every grouped rational summand is a square-free product of the roots
times a passive scalar and one word per active index. Repeated roots
are absorbed into the passive coefficient in characteristic two.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Correction

variable {F : Type} [Field F]

theorem Passive.mul {x y : Residue F} (hx : Passive x) (hy : Passive y) :
    Passive (x * y) := by
  constructor
  · intro u i
    have hr : diffRoot u i (x * y) = c u u x * diffRoot u i y + c u u y * diffRoot u i x :=
      Rational.leibniz (F := F) (c u u) (dv F u i) x y
    rw [hr, hy.1, hx.1, mul_zero, mul_zero, add_zero]
  intro u i
  have hr : diff u u i (x * y) = c u u x * diff u u i y + c u u y * diff u u i x :=
    Rational.leibniz (F := F) (c u u) (weights u u i) x y
  rw [hr, hy.2, hx.2, mul_zero, mul_zero, add_zero]

theorem Passive.square [CharP F 2] (x : Residue F) : Passive (x ^ 2) := by
  constructor
  · intro u i
    unfold diffRoot
    rw [diff_pow_zero]
  intro u i
  unfold diff
  rw [diff_pow_zero]

namespace PairedLift

def Basic (z : Residue F) : Prop :=
  ∃ (c : Residue F) (E : Finset ℕ) (f : ℕ → Word), Passive c ∧
    c * ∏ i ∈ E, (f i).eval (symbol (2 * i)) = z

theorem Basic.mul {x y : Residue F} (hx : Basic x) (hy : Passive y) :
    Basic (x * y) := by
  obtain ⟨c, E, f, hc, rfl⟩ := hx
  exact ⟨c * y, E, f, hc.mul hy, mul_right_comm ..⟩

theorem Basic.mul_letter {z : Coeff F} (h : Basic z) (i : ℕ) (x : Letter) :
    Basic (z * symbol (2 * i) x) := by
  obtain ⟨c, E, f, hc, rfl⟩ := h
  by_cases hi : i ∈ E
  · let g := Function.update f i (Word.cons x (f i))
    refine ⟨c, E, g, hc, ?_⟩
    have he : (∏ j ∈ E.erase i, (g j).eval (symbol (F := F) (2 * j))) =
        ∏ j ∈ E.erase i, (f j).eval (symbol (F := F) (2 * j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show g j = f j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [← Finset.mul_prod_erase E (fun j ↦ (g j).eval (symbol (F := F) (2 * j))) hi,
      ← Finset.mul_prod_erase E (fun j ↦ (f j).eval (symbol (F := F) (2 * j))) hi, he,
      show g i = Word.cons x (f i) from Function.update_self ..]
    simp only [Word.eval, Word.letters, List.map_cons, List.prod_cons]
    ring
  · let g := Function.update f i (Word.cons x .one)
    refine ⟨c, insert i E, g, hc, ?_⟩
    have he : (∏ j ∈ E, (g j).eval (symbol (F := F) (2 * j))) =
        ∏ j ∈ E, (f j).eval (symbol (F := F) (2 * j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
      rw [show g j = f j from Function.update_of_ne hji _ _]
    rw [Finset.prod_insert hi, he, show g i = Word.cons x .one from Function.update_self ..]
    simp only [Word.eval, Word.letters, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil, mul_one]
    ring

def v (i : ℕ) : Residue F := symbol (2 * i + 1) (.initial 0)

def Block (z : Residue F) : Prop :=
  ∃ (J : Finset ℕ) (y : Residue F), Basic y ∧ (∏ i ∈ J, v i) * y = z

theorem Block.mul_root [CharP F 2] {x : Residue F} (hx : Block x) (i : ℕ) :
    Block (x * v i) := by
  obtain ⟨J, y, hy, rfl⟩ := hx
  by_cases h : i ∈ J
  · refine ⟨J.erase i, y * v i ^ 2, hy.mul (Passive.square _), ?_⟩
    rw [← Finset.mul_prod_erase J v h]
    ring
  exact ⟨insert i J, y, hy, by rw [Finset.prod_insert h]; ring⟩

theorem Block.mul_letter [CharP F 2] {z : Residue F} (h : Block z) (j : ℕ) (x : Letter) :
    Block (z * symbol j x) := by
  classical
  by_cases hj : j = 2 * (j / 2)
  · obtain ⟨J, y, hy, rfl⟩ := h
    exact ⟨J, _, hy.mul_letter (j / 2) x, by rw [← hj, mul_assoc]⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
  by_cases hx : x = .initial 0
  · subst x
    exact h.mul_root _
  have hp : Passive (symbol (F := F) (2 * i + 1) x) := by
    constructor
    · intro u k
      have hn : (2 * i + 1, x) ≠ root k := fun e ↦ hx (congrArg Prod.snd e)
      exact (Rational.diff_X (F := F) (c u u) (dv F u k) (2 * i + 1, x)).trans (ite_eq_right hn)
    intro u k
    exact (Rational.diff_X (F := F) (c u u) (weights u u k) (2 * i + 1, x)).trans
      (ite_eq_right (show 2 * i + 1 ≠ 2 * k by omega))
  obtain ⟨J, y, hy, rfl⟩ := h
  exact ⟨J, _, hy.mul hp, (mul_assoc ..).symm⟩

theorem block_of_grouped [CharP F 2] {z : Residue F} (hz : Grouped 2 z) : Block z := by
  obtain ⟨c, E, f, _, rfl⟩ := hz
  induction E using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    exact ⟨∅, c ^ 2, ⟨c ^ 2, ∅, fun _ ↦ .one, Passive.square c, by simp⟩, by simp⟩
  | insert i E hi ih =>
    rw [Finset.prod_insert hi, mul_comm ((f i).eval _), ← mul_assoc]
    let y := c ^ 2 * ∏ j ∈ E, (f j).eval (letterVar F j)
    have H (xs : List Letter) : Block (y * (xs.map (letterVar F i)).prod) := by
      induction xs with
      | nil => simpa using ih
      | cons x w hw =>
        rw [List.map_cons, List.prod_cons, mul_comm (letterVar F i x), ← mul_assoc]
        exact hw.mul_letter i x
    exact H (f i).letters

end PairedLift
end ScottishThirty.Deformation.Range
end
