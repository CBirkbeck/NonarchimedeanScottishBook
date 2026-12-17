module

public import LocalPerfectoid.Questions.Q02.BoundaryCompletion

/-!
# Completing the annulus

The circle exponents (a,b) correspond to u^(a+b) y^b on the annulus.
Thus the outer endpoint multiplies the inner monomial by d^(-(a+b)).
The normalised monomial is scaled by d^max(a+b,0), where d² = p² p^(1/p).
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

def height (i : circle p) : ℚ := i.val.1 + i.val.2.1

omit [Fact p.Prime] in
theorem height_grid (i : circle p) : InGrid p (height i) := i.property.1.add i.property.2.1

omit [Fact p.Prime] in
theorem height_add (i j : circle p) : height (i + j) = height i + height j := by
  change i.val.1 + j.val.1 + (i.val.2.1 + j.val.2.1) = _
  unfold height
  abel

omit [Fact p.Prime] in
theorem height_zero (p : ℕ) : height (0 : circle p) = 0 := zero_add (0 : ℚ)

structure Model (e : GaussMap K M F) (p : ℕ) [Fact p.Prime] [IsAlgClosed K] where
  S : ChangeSystem e p
  L : Powers K p
  hL : L.val 1 ^ 2 = (p : K) ^ 2 * scalarRoots K p 1
  hLsm : ‖L.val 1‖ < 1
  hs : ‖(p : K)‖ < 1

namespace Model
variable [IsAlgClosed K] (A : Model e p)

def scale (i : circle p) : K := A.L.val (max (height i) 0)

theorem scale_ne (i : circle p) : A.scale i ≠ 0 := by
  apply A.L.ne_zero
  rcases le_total (height i) 0 with h | h
  · rw [max_eq_right h]; exact grid_zero _
  · rw [max_eq_left h]; exact height_grid _

variable [CompleteSpace K] [IsUltrametricDist F]
attribute [local instance] alg

def bd : Boundary K (D e p) (circle p) where
  m := A.S.m
  weight i := A.L.val (-height i)
  zero := A.S.m_zero
  add := A.S.m_add
  wzero := by rw [height_zero, neg_zero, A.L.zero]
  wadd i j := by rw [height_add, neg_add, A.L.add (height_grid i).neg (height_grid j).neg]
  norm := A.S.norm_m A.hs
  bound := A.S.coeff A.hs

theorem weight_zero (i : circle p) (h : height i = 0) : A.bd.weight i = 1 := by
  change A.L.val (-height i) = 1
  rw [h, neg_zero, A.L.zero]

theorem scale_norm (i : circle p) : ‖A.scale i‖ * ‖A.bd.gen i‖ = 1 := by
  have hp : ‖A.L.val 1‖ ≤ 1 := A.hLsm.le
  rw [A.bd.norm_eq, A.bd.g_gen, A.bd.norm, A.bd.outer_gen]
  change ‖A.L.val (max (height i) 0)‖ * max 1 ‖A.L.val (-height i)‖ = 1
  rcases le_total (height i) 0 with h | h
  · rw [max_eq_right h, A.L.zero, norm_one, one_mul]
    exact max_eq_left (A.L.norm_le_one hp (height_grid i).neg (neg_nonneg.mpr h))
  · rw [max_eq_left h, mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, ← norm_mul,
      ← A.L.add (height_grid i) (height_grid i).neg, add_neg_cancel, A.L.zero, norm_one]
    exact max_eq_right (A.L.norm_le_one hp (height_grid i) h)

abbrev C := A.bd.ring

attribute [local instance] Boundary.alg

def c (i : circle p) : A.C := A.scale i • A.bd.gen i

theorem c_norm (i : circle p) : ‖A.c i‖ = 1 := by
  rw [c, norm_smul, A.scale_norm]

theorem family : GaussFamily K A.c := A.bd.family A.scale A.scale_norm

theorem c_root (i : circle p) : ∃ y : A.C, y ^ p = A.c i := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (A.scale i) (Fact.out : p.Prime).pos
  let j : circle p := ⟨root p i.val, root_circle i.property⟩
  have he : p • j = i := Subtype.ext (root_pow p i.val)
  refine ⟨b • A.bd.gen j, ?_⟩
  rw [smul_pow, hb, ← A.bd.gen_pow, he]
  rfl

theorem g_c (i : circle p) : A.bd.g (A.c i) = A.scale i • A.S.m i := by
  rw [c, map_smul, Boundary.g_gen]
  rfl

omit [CompleteSpace K] [IsUltrametricDist F] in
theorem test_power : (A.scale (target p) ^ p) ^ p = (p : K) ^ 2 * scalarRoots K p 1 := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have he : height (target p) = 2 / (p : ℚ) / (p : ℚ) := by
    change (-1 : ℚ) / p / p + 3 / p / p = _
    rw [← add_div, ← add_div]
    norm_num
  rw [scale, max_eq_left (he ▸ (by positivity) : 0 ≤ height (target p)),
    ← pow_mul, ← (A.L.pow (height_grid _) (p * p)).2, he, Nat.cast_mul,
    mul_assoc, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', ← A.hL]
  simpa only [Nat.cast_ofNat] using A.L.val_natCast 2

theorem test_value : A.bd.g (A.c (target p)) = A.scale (target p) • z e p (target p) := by
  rw [A.g_c, A.S.m_base]
  change (p : ℚ)⁻¹ • ((p : ℚ)⁻¹ • (0 : ℕ →₀ ℚ)) = 0
  rw [smul_zero, smul_zero]

def ui (p : ℕ) : circle p := ⟨U, (U_mem p).1⟩

def u : A.C := A.bd.gen (ui p)

theorem u_inner : A.bd.g A.u = restrict e p (uB e p) := by
  rw [u, Boundary.g_gen]
  exact A.S.m_base _ rfl

theorem u_unit : IsUnit A.u := by
  have h : -U ∈ circle p :=
    ⟨(grid_one p).neg, by simpa [U] using grid_zero p, by simp [U],
      fun j ↦ by simpa [U] using grid_zero p⟩
  apply IsUnit.of_mul_eq_one (A.bd.gen ⟨-U, h⟩)
  rw [u, ← A.bd.gen_add, show ui p + ⟨-U, h⟩ = (0 : circle p) from Subtype.ext (add_neg_cancel U),
    A.bd.gen_zero]

theorem u_outer : 1 < A.bd.outer A.u := by
  rw [u, A.bd.outer_gen]
  change 1 < ‖A.L.val (-height (ui p))‖
  rw [A.L.neg (height_grid _), show height (ui p) = 1 from add_zero (1 : ℚ), norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (A.L.ne_zero (grid_one p)))).mpr A.hLsm

end Model
end ScottishBook.Question02.Toric
end
end
