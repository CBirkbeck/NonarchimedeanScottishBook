module

public import LocalPerfectoid.Questions.Q35.GluedDiscUniform

/-!
# Functions supported on a single branch

On the right branch of pair i, use the product vanishing at the 2(i+1)
gluing points, divided by π^(i+1). All other branches are zero.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
open TauCeti.Huber Polynomial

variable {K : Type} [NontriviallyNormedField K] (d : Data K)

/-- Integral scalar `a/π` at the chosen points, extended by zero elsewhere. -/
def t (a : K) : d.A :=
  if h : ‖a‖ = ‖d.π‖ then
    d.ofIntegral (fun _ _ => C (a/d.π)) ⟨fun _ _ _ => rfl, fun _ _ _ hv => by
      rw [hv.c, norm_div, h, div_self d.pos.ne']⟩
  else 0

theorem t_integral (a : K) : d.t a ∈ d.L := by
  unfold t
  split
  · exact (show ∀ z h, d.ofIntegral z h ∈ d.L from fun _ h => h) _ _
  · exact zero_mem _

theorem coord_t (i : ℕ) (b : Bool) (a : K) (ha : a ∈ d.S i) :
    d.coord i b (d.t a) = C (a/d.π) := by
  unfold t
  rw [dite_eq_left (d.size i _ ha)]
  rfl

def F (i : ℕ) : d.A := ∏ a ∈ d.S i, (d.w - d.u.val * d.t a)

theorem F_integral (i : ℕ) : d.F i ∈ d.L :=
  d.L.prod_mem (fun a _ => d.L.sub_mem (show d.w ∈ d.L from
    ⟨fun _ _ _ => rfl, fun _ _ _ hv => hv.x⟩)
      (d.L.mul_mem d.scalar_mem (d.t_integral a)))

theorem coord_F (i : ℕ) (b : Bool) :
    d.coord i b (d.F i) = ∏ a ∈ d.S i, (X - C a) := by
  unfold F
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro a ha
  rw [map_sub, map_mul, coord_w, coord_u, d.coord_t i b a ha, ← map_mul,
    mul_div_cancel₀ _ d.nonzero]

theorem F_vanishes (i : ℕ) (a : K) (ha : a ∈ d.S i) :
    (d.coord i true (d.F i)).eval a = 0 := by
  rw [coord_F, eval_prod]
  exact Finset.prod_eq_zero ha (by simp)

def onRight (i : ℕ) : Family K :=
  fun j b => if j = i ∧ b = true then d.coord i true (d.F i) else 0

theorem onRight_integral (i : ℕ) : d.onRight i ∈ d.integral := by
  constructor
  · intro j a ha
    by_cases h : j = i
    · subst j
      simp [onRight, d.F_vanishes i a ha]
    · simp [onRight, h]
  · intro j b v hv
    unfold onRight
    split
    · exact (d.F_integral i).2 i true v hv
    · exact hv.zero.le.trans zero_le_one

def x (i : ℕ) : d.A := d.ofIntegral _ (d.onRight_integral i)

theorem x_integral (i : ℕ) : d.x i ∈ d.L := d.onRight_integral i

theorem x_sq (i : ℕ) : d.x i ^ 2 = d.x i * d.F i := by
  rw [sq]
  apply Subtype.ext
  funext j b
  change d.onRight i j b * d.onRight i j b = d.onRight i j b * d.coord j b (d.F i)
  unfold onRight
  split
  · next h => rw [h.1, h.2]
  · rw [zero_mul, zero_mul]

def z (i : ℕ) : d.A := (↑d.u⁻¹ : d.A)^(i+1) * d.x i

/-- After shrinking, the square is a product of integral elements. -/
theorem z_sq (i : ℕ) :
    d.z i ^ 2 = d.x i * ∏ a ∈ d.S i, (d.w * ↑d.u⁻¹ - d.t a) := by
  rw [z, mul_pow, ← pow_mul, Nat.mul_comm (i+1) 2, ← d.count i, d.x_sq,
    mul_left_comm, F, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul, mul_comm]

theorem eval_left (i : ℕ) : (d.coord i false (d.z i)).eval 0 = 0 := by
  have he : d.coord i false (d.x i) = 0 := by
    change d.onRight i i false = 0
    simp [onRight]
  rw [z, map_mul, he, mul_zero, eval_zero]

theorem eval_right (i : ℕ) :
    ‖(d.coord i true (d.z i)).eval 0‖ = ‖d.π‖⁻¹ ^ (i+1) * ‖d.π‖ ^ (d.S i).card := by
  have he : d.coord i true (d.x i) = ∏ a ∈ d.S i, (X - C a) := by
    change d.onRight i i true = _
    simp [onRight, coord_F]
  have hi : d.coord i true ↑d.u⁻¹ = C d.π⁻¹ := rfl
  rw [z, map_mul, map_pow, hi, he, eval_mul, eval_pow, eval_C, eval_prod, norm_mul,
    norm_pow, norm_inv, norm_prod]
  congr 1
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro a ha
  simp [d.size i a ha]

theorem eval_gap (i : ℕ) :
    ‖d.π‖ ^ (d.branch i).S.card <
      ‖d.π‖ ^ i * ‖((d.branch i).left (d.z i)).eval 0 - ((d.branch i).right (d.z i)).eval 0‖ := by
  change ‖d.π‖ ^ (d.S i).card < ‖d.π‖ ^ i *
    ‖(d.coord i false (d.z i)).eval 0 - (d.coord i true (d.z i)).eval 0‖
  rw [eval_left, zero_sub, norm_neg, eval_right, ← mul_assoc, pow_succ, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ d.pos.ne', one_pow, one_mul]
  exact lt_mul_of_one_lt_left (pow_pos d.pos _) ((one_lt_inv₀ d.pos).mpr d.small)

end LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
