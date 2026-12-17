module

public import LocalPerfectoid.Questions.Q30.PairSurjection
public import LocalPerfectoid.Questions.Q30.FreeInduction

/-!
# Exactness across a rational cut for the uniform example

The image of the difference map is stable under multiplication by
global sections. The free-coordinate induction promotes exact lifting
in the common kernel to exact lifting on the entire overlap.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Annulus.Paired Radii PairedLift Patching
variable {F : Type} [Field F] {l r t : ℝ}

theorem shifts (q : ℚ) (hq : (q : ℝ) < b) : Nonempty (Shifts q) :=
  Shifts.exists_of_cut hq (fun i ↦ ((irrational_s i).ne_rat q).symm)

theorem mul_difference (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (z : Piece F a b) (x : Piece F t t) (hx : x ∈ (difference hl hr).range) :
    restrict (ha.trans hl) le_rfl (hr.trans hb) z * x ∈ (difference hl hr).range := by
  obtain ⟨⟨u, v⟩, rfl⟩ := hx
  refine ⟨(restrict ha hl (hr.trans hb) z * u, restrict (ha.trans hl) hr hb z * v), ?_⟩
  change restrict hl le_rfl le_rfl (_ * u) - restrict le_rfl le_rfl hr (_ * v) =
    _ * (restrict hl le_rfl le_rfl u - restrict le_rfl le_rfl hr v)
  rw [map_mul, map_mul, restrict_twice, restrict_twice, mul_sub]

variable [CharP F 2] [PerfectRing F 2]

theorem difference_onto (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (ht : t < b) (S : Shifts t) : Difference F hl hr := by
  have he : (difference (F := F) hl hr).range = ⊤ := by
    apply free_subgroup_top (ha.trans hl) ht
    · exact fun x hx ↦ onto_fixed S ha hl hr hb x ((fixed_iff x).mpr hx)
    exact mul_difference ha hl hr hb
  intro x
  obtain ⟨⟨u, v⟩, h⟩ : x ∈ (difference hl hr).range := by rw [he]; trivial
  exact ⟨u, v, h⟩

theorem rational_cut (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    Cut (restrict (F := F) le_rfl hl.le hr.le) (restrict hl.le hr.le le_rfl)
      (restrict hl.le le_rfl le_rfl) (restrict le_rfl le_rfl hr.le) := by
  obtain ⟨S⟩ := shifts q (hr.trans_le hb)
  exact cut _ _ (difference_onto (F := F) ha hl.le hr.le hb (hr.trans_le hb) S)

end ScottishThirty.Deformation.Range
end
