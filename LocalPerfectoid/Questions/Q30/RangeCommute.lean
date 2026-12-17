module
public import LocalPerfectoid.Questions.Q30.RangeWeights

/-! # Commutation of root derivatives with the paired equations -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Correction UniformSpace
variable {F : Type} [Field F] {t : ℝ}

theorem partial_even (t : ℝ) (i j : ℕ) (x : Letter) :
    rootOp (F := F) t j (c t t (symbol (2 * i) x)) = 0 := by
  rw [rootOp_const]
  have hn : (2 * i, x) ≠ root j := fun h ↦ by
    have h' : 2 * i = 2 * j + 1 := congrArg Prod.fst h
    omega
  exact (Rational.diff_X (F := F) (c t t) (dv F t j) (2 * i, x)).trans (ite_eq_right hn)

theorem root_value (t : ℝ) (i j : ℕ) {u : ℝ} (xs : List (Term u)) :
    rootOp (F := F) t j (value (unit (1, 0)) (unit (0, 1)) (c t t ∘ symbol (2 * i)) xs) = 0 := by
  have hp (l : List Letter) :
      rootOp (F := F) t j (l.map (c t t ∘ symbol (2 * i))).prod = 0 := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, term_one] using
        rootOp_mono (F := F) t j 0
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, rootOp_rule, ih, Function.comp_apply,
        partial_even, mul_zero, mul_zero, add_zero]
  induction xs with
  | nil => rw [value_nil, map_zero]
  | cons x xs ih =>
    rw [value_cons, map_add, ih, Term.eval, power_eq, rootOp_rule,
      hp, rootOp_mono, mul_zero, mul_zero, add_zero, add_zero]

def bracket (i : ℕ) (hi : t ≤ s i) (j : ℕ) : Fibre F t →+ Fibre F t :=
  (rootOp t j).comp (δ i hi) - (δ i hi).comp (rootOp t j)

theorem bracket_apply (i : ℕ) (hi : t ≤ s i) (j : ℕ) (x : Fibre F t) :
    bracket i hi j x = rootOp t j (δ i hi x) - δ i hi (rootOp t j x) := rfl

theorem bracket_rule (i : ℕ) (hi : t ≤ s i) (j : ℕ) (x y : Fibre F t) :
    bracket i hi j (x * y) = x * bracket i hi j y + y * bracket i hi j x := by
  simp only [bracket_apply, δ_rule, rootOp_rule, map_add]
  ring

private theorem bracket_X (i : ℕ) (hi : t ≤ s i) (j : ℕ) (k : Var) :
    bracket (F := F) i hi j (c t t (algebraMap (MvPolynomial Var F) (Residue F)
      (MvPolynomial.X k))) = 0 := by
  rw [bracket_apply, δ_const, rootOp_const, diff, diffRoot, Rational.diff_X, Rational.diff_X]
  have hz : δ (F := F) i hi (dv F t j k) = 0 := by
    unfold dv
    split
    · simpa only [term_one] using δ_mono (F := F) i hi 0
    exact map_zero _
  rw [hz, sub_zero]
  unfold weights
  split
  · exact root_value t i j _
  exact map_zero _

private theorem bracket_poly (i : ℕ) (hi : t ≤ s i) (j : ℕ) (x : MvPolynomial Var F) :
    bracket i hi j (c t t (algebraMap _ (Residue F) x)) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [bracket_apply, δ_const, rootOp_const, diff, diffRoot, Rational.diff_C, Rational.diff_C,
      map_zero, map_zero, sub_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | mul_X x k hx =>
    rw [map_mul, map_mul, bracket_rule, bracket_X, hx, mul_zero, mul_zero, add_zero]

theorem bracket_c (i : ℕ) (hi : t ≤ s i) (j : ℕ) (a : Residue F) :
    bracket i hi j (c t t a) = 0 := by
  let g := algebraMap (MvPolynomial Var F) (Residue F)
  obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (MvPolynomial Var F) a
  have hgy : g y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have e : a * g y = g x := by rw [← h]; exact div_mul_cancel₀ _ hgy
  have he := bracket_poly i hi j x
  change bracket i hi j (c t t (g x)) = 0 at he
  rw [← e, map_mul, bracket_rule, show bracket i hi j (c t t (g y)) = 0 from
    bracket_poly i hi j y, mul_zero, zero_add] at he
  exact ((Ne.isUnit hgy).map (c t t)).mul_right_eq_zero.mp he

theorem commute (i : ℕ) (hi : t ≤ s i) (j : ℕ) (x : Fibre F t) :
    rootOp t j (δ i hi x) = δ i hi (rootOp t j x) := by
  have h : Continuous (bracket (F := F) i hi j) :=
    ((rootOp_cont t j).comp (δ_cont i hi)).sub ((δ_cont i hi).comp (rootOp_cont t j))
  rw [← sub_eq_zero, ← bracket_apply]
  refine Completion.induction_on x (isClosed_eq h continuous_const) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha a b ha hb => rw [Completion.coe_add, map_add, ha, hb, add_zero]
  | hm e a =>
    change bracket i hi j (term e a) = 0
    rw [term_const, bracket_rule, bracket_c, bracket_apply, rootOp_mono, δ_mono, map_zero, map_zero,
      sub_zero, mul_zero, mul_zero, add_zero]

end ScottishThirty.Deformation.Range
end
