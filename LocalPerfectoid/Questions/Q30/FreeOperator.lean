module
public import LocalPerfectoid.Questions.Q30.RangeCommute

/-! # Commuting root derivatives on a Gauss fibre -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii UniformSpace
variable {F : Type} [Field F]

private theorem kill_generators (t : ℝ) (B : Fibre F t →+ Fibre F t)
    (hc : Continuous B) (hd : ∀ x y, B (x * y) = x * B y + y * B x)
    (hm : ∀ e : Exp, B (term e 1) = 0)
    (hX : ∀ k : Var, B (c t t (algebraMap (MvPolynomial Var F) (Residue F)
      (MvPolynomial.X k))) = 0)
    (hC : ∀ a : F, B (c t t (algebraMap (MvPolynomial Var F) (Residue F)
      (MvPolynomial.C a))) = 0)
    (x : Fibre F t) : B x = 0 := by
  have hpoly (z : MvPolynomial Var F) : B (c t t (algebraMap _ (Residue F) z)) = 0 := by
    induction z using MvPolynomial.induction_on with
    | C a => exact hC a
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_zero]
    | mul_X u k hu => rw [map_mul, map_mul, hd, hX, hu, mul_zero, mul_zero, add_zero]
  have hres (a : Residue F) : B (c t t a) = 0 := by
    let g := algebraMap (MvPolynomial Var F) (Residue F)
    obtain ⟨u, v, hv, h⟩ := IsFractionRing.div_surjective (MvPolynomial Var F) a
    have hgv : g v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hv)
    have e : a * g v = g u := by rw [← h]; exact div_mul_cancel₀ _ hgv
    have he := hpoly u
    change B (c t t (g u)) = 0 at he
    rw [← e, map_mul, hd, show B (c t t (g v)) = 0 from hpoly v, mul_zero, zero_add] at he
    exact ((Ne.isUnit hgv).map (c t t)).mul_right_eq_zero.mp he
  refine Completion.induction_on x (isClosed_eq hc continuous_const) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha a b ha hb => rw [Completion.coe_add, map_add, ha, hb, add_zero]
  | hm e a =>
    change B (term e a) = 0
    rw [term_const, hd, hres, hm, mul_zero, mul_zero, add_zero]

private theorem root_dv (t : ℝ) (i j : ℕ) (k : Var) :
    rootOp t i (dv F t j k) = 0 := by
  unfold dv
  split
  · simpa only [term_one] using rootOp_mono (F := F) t i 0
  exact map_zero _

theorem rootOp_commute (t : ℝ) (i j : ℕ) (x : Fibre F t) :
    rootOp t i (rootOp t j x) = rootOp t j (rootOp t i x) := by
  let B : Fibre F t →+ Fibre F t :=
    (rootOp t i).comp (rootOp t j) - (rootOp t j).comp (rootOp t i)
  have hb (y : Fibre F t) : B y = rootOp t i (rootOp t j y) - rootOp t j (rootOp t i y) := rfl
  rw [← sub_eq_zero, ← hb]
  apply kill_generators t B
  · exact ((rootOp_cont t i).comp (rootOp_cont t j)).sub ((rootOp_cont t j).comp (rootOp_cont t i))
  · intro y z
    simp only [hb, rootOp_rule, map_add]
    ring
  · intro e
    rw [hb, rootOp_mono, rootOp_mono, map_zero, map_zero, sub_zero]
  · intro k
    rw [hb, rootOp_const, rootOp_const, diffRoot, diffRoot, Rational.diff_X, Rational.diff_X,
      root_dv, root_dv, sub_zero]
  · intro a
    rw [hb, rootOp_const, rootOp_const, diffRoot, diffRoot, Rational.diff_C, Rational.diff_C,
      map_zero, map_zero, sub_zero]

theorem rootOp_square [CharP F 2] (t : ℝ) (i : ℕ) (x : Fibre F t) :
    rootOp t i (rootOp t i x) = 0 := by
  let B : Fibre F t →+ Fibre F t := (rootOp t i).comp (rootOp t i)
  have hb (y : Fibre F t) : B y = rootOp t i (rootOp t i y) := rfl
  have : Nontrivial (Fibre F t) := NormOneClass.nontrivial
  let : CharP (Fibre F t) 2 := charP_of_injective_ringHom (c (k := Residue F) t t).injective 2
  change B x = 0
  apply kill_generators t B
  · exact (rootOp_cont t i).comp (rootOp_cont t i)
  · intro y z
    simp only [hb, rootOp_rule, map_add]
    rw [mul_comm (rootOp t i z) (rootOp t i y), add_add_add_comm, CharTwo.add_self_eq_zero,
      add_zero]
  · intro e
    rw [hb, rootOp_mono, map_zero]
  · intro k
    rw [hb, rootOp_const, diffRoot, Rational.diff_X, root_dv]
  · intro a
    rw [hb, rootOp_const, diffRoot, Rational.diff_C, map_zero]

end ScottishThirty.Deformation.Range
end
