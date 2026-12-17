module

public import LocalPerfectoid.Questions.Q30.Correction
public import LocalPerfectoid.Questions.Q30.GaussField
public import LocalPerfectoid.Questions.Q30.Derivative
public import LocalPerfectoid.Questions.Q30.Rational

/-! # The recursive variables as actual Laurent polynomials
Use the initial letters and all correction words at every index. The
quotient rule costs nothing for nonzero residue-field denominators. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Correction Rational IsUltrametricDist

variable {k : Type} [Field k] {l r t : ℝ}

def unit (i : Exp) : (R k l r)ˣ where
  val := term i 1
  inv := term (-i) 1
  val_inv := by rw [term_mul, add_neg_cancel, one_mul, term_one]
  inv_val := by rw [term_mul, neg_add_cancel, one_mul, term_one]

theorem unit_mul (i j : Exp) : (unit i : (R k l r)ˣ) * unit j = unit (i + j) := by
  apply Units.ext
  change term i 1 * term j 1 = (term (i + j) 1 : R k l r)
  rw [term_mul, one_mul]

theorem unit_pow (i : Exp) (n : ℕ) : (unit i : (R k l r)ˣ) ^ n = unit (n • i) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact Units.ext term_one.symm
  | succ n ih => rw [pow_succ, ih, unit_mul, add_smul, one_smul]

theorem unit_zpow (i : Exp) (d : ℤ) : (unit i : (R k l r)ˣ) ^ d = unit (d • i) := by
  cases d with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, unit_pow]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, neg_smul, natCast_zsmul, unit_pow]
    exact Units.ext rfl

theorem power_eq (d m : ℤ) :
    power (unit (1, 0)) (unit (0, 1)) d m = (term (d, m) 1 : R k l r) := by
  rw [power, unit_zpow, unit_zpow, unit_mul]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rfl

theorem gauss : GaussBound (unit (1, 0) : (R k t t)ˣ) (unit (0, 1)) t := by
  intro d m
  rw [power_eq, norm_term _ one_ne_zero, W, max_self, wt, sub_eq_add_neg, add_comm]

section Rational
variable {σ F K : Type} [Field F] [NormedCommRing K] [IsUltrametricDist K]

theorem diff_bound (ρ : RatField σ F →+* K) (w : σ → K)
    (hρ : ∀ a, a ≠ 0 → ‖ρ a‖ = 1) (hw : ∀ j, ‖w j‖ ≤ 1)
    (a : RatField σ F) : ‖diff ρ w a‖ ≤ 1 := by
  let f := algebraMap (MvPolynomial σ F) (RatField σ F)
  have hu (x : RatField σ F) : ‖ρ x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    exact (hρ _ h).le
  have hp (x : MvPolynomial σ F) : ‖diff ρ w (f x)‖ ≤ 1 := by
    induction x using MvPolynomial.induction_on with
    | C a => simp [f, diff_C]
    | add x y hx hy =>
      rw [map_add, map_add]
      exact (norm_add_le_max _ _).trans (max_le hx hy)
    | mul_X x j hx =>
      rw [map_mul, leibniz]
      apply (norm_add_le_max ..).trans
      refine max_le ((norm_mul_le_of_le (hu _) ?_).trans (one_mul _).le)
        ((norm_mul_le_of_le (hu _) hx).trans (one_mul _).le)
      simpa only [f, diff_X] using hw j
  obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ F) a
  have hfy : f y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have h : a * f y = f x := by rw [← he]; exact div_mul_cancel₀ _ hfy
  have eq := leibniz ρ w a (f y)
  rw [h, ← sub_eq_iff_eq_add'] at eq
  have hn := norm_add_le_max (diff ρ w (f x)) (-(ρ a * diff ρ w (f y)))
  rw [norm_neg, ← sub_eq_add_neg] at hn
  replace hn := hn.trans (max_le (hp x) ((norm_mul_le_of_le (hu a) (hp y)).trans (one_mul _).le))
  rw [eq] at hn
  have ht := norm_mul_le_of_le (hu (f y)⁻¹) hn
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfy, map_one, one_mul, one_mul] at ht

end Rational

abbrev Var := ℕ × Letter
abbrev Residue (F : Type) [Field F] := Coeff F

variable {F : Type} [Field F]

abbrev symbol (i : ℕ) (j : Letter) : Residue F := letterVar F i j

def weights (t : ℝ) (i : ℕ) : Var → R (Residue F) t t :=
  extra (unit (1, 0)) (unit (0, 1)) (c t t) i t

theorem weights_le (i : ℕ) (j : Var) : ‖weights (F := F) t i j‖ ≤ 1 := by
  unfold weights extra
  split
  · exact inner_bound (fun _ ↦ const_le _) gauss le_rfl _
  simp

end ScottishThirty.Annulus
end
