module
public import LocalPerfectoid.Questions.Q39.Coordinate
public import TauCeti.RingTheory.Affinoid.MaximumModulus

/-! # An intrinsic unit test on positive-dimensional affinoid domains

The unit used to rescale the test may depend on a finite list, but
is fixed for every positive power of the tested element.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti Huber Polynomial
open scoped Classical

def UnitBound {B : Type} [CommRing B] (x : B) : Prop :=
  ∀ (c : ℕ → B) (n : ℕ), ∃ b : Bˣ,
    ∀ i, i ≤ n → ∀ m : ℕ, 0 < m → IsUnit (1 - c i * (b.val * x ^ m))

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
    {x : B}
include hB

theorem unitBound_of_sup [Nontrivial B] (hx : supSeminorm K x ≤ 1) : UnitBound x := by
  intro c n
  let D : ℝ := (Finset.range (n + 1)).sup' (by simp) (fun i ↦ supSeminorm K (c i))
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm K D
  have hd (i : ℕ) (hi : i ≤ n) : supSeminorm K (c i) < ‖a‖ :=
    lt_of_le_of_lt (Finset.le_sup' (fun i ↦ supSeminorm K (c i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) ha
  have ha0 := (supSeminorm_nonneg _).trans_lt (hd 0 (Nat.zero_le _))
  let b := (Units.mk0 a (norm_pos_iff.mp ha0))⁻¹
  refine ⟨Units.map (algebraMap K B).toMonoidHom b, fun i hi m hm ↦ ?_⟩
  apply isUnit_one_sub_of_supSeminorm_lt_one (hB.bddAbove_range_pointNorm _)
  change supSeminorm K (c i * (algebraMap K B a⁻¹ * x ^ m)) < 1
  refine (hB.supSeminorm_mul_le _ _).trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (hB.supSeminorm_mul_le _ _) (supSeminorm_nonneg _)) ?_
  rw [supSeminorm_pow x hm.ne', supSeminorm_algebraMap, norm_inv, ← mul_assoc, ← div_eq_mul_inv]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (div_nonneg (supSeminorm_nonneg _) ha0.le)
    (pow_le_one₀ (supSeminorm_nonneg _) hx)) ((div_lt_one ha0).mpr (hd _ hi))

theorem sup_of_unitBound [IsDomain B] (hpos : ¬ IsField B) (hx : UnitBound x) :
    supSeminorm K x ≤ 1 := by
  obtain ⟨d, g, hg, hfin⟩ := hB.exists_finite_injective
  let T := Affinoid.Tate K d
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K T B := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : Module.Finite T B := hfin
  have : Algebra.IsIntegral T B := Algebra.IsIntegral.of_finite T B
  have : FaithfulSMul T B := (faithfulSMul_iff_algebraMap_injective T B).mpr hg
  obtain ⟨s⟩ : Nonempty (Fin d) := by
    by_contra! h
    exact hpos (isField_of_isIntegral_of_isField' (R := T) field_empty)
  let n := (⊤ : Submodule T B).spanFinrank
  obtain ⟨b, hb⟩ := hx (fun i ↦ g (coord K s ^ (i + 1))) n
  have hs (m : ℕ) (hm : 0 < m) : supSeminorm K (b.val * x ^ m) ≤ 1 := by
    let y := b.val * x ^ m
    have hy := Algebra.IsIntegral.isIntegral (R := T) y
    have hq := coeff_bound s (minpoly T y) (minpoly.monic hy) n
      (minpoly.natDegree_le_spanFinrank T y) fun i hi ↦ unit_reverse (R := T) y
        (by exact norm_pos_iff.mp (by rw [coord_norm]; exact zero_lt_one)) (hb _ hi _ hm)
    have : Nonempty (Fin (minpoly T y).natDegree) := ⟨⟨0, minpoly.natDegree_pos hy⟩⟩
    change supSeminorm K y ≤ 1
    rw [hB.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := T) y]
    apply ciSup_le
    intro i
    apply Real.rpow_le_one (supSeminorm_nonneg _)
    · rw [TauCeti.MvPowerSeries.supSeminorm_eq_norm]
      exact hq _ i.isLt
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le))
  by_contra! h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (supSeminorm K (↑b⁻¹ : B)) h
  have e := (hB.supSeminorm_mul_le (↑b⁻¹ : B) (b.val * x ^ (m + 1))).trans
    (mul_le_of_le_one_right (supSeminorm_nonneg _) (hs (m + 1) (Nat.succ_pos _)))
  rw [← mul_assoc, Units.inv_mul, one_mul, supSeminorm_pow _ (Nat.succ_ne_zero _)] at e
  exact hm.not_ge ((pow_le_pow_right₀ h.le (Nat.le_succ _)).trans e)

theorem unitBound_iff [IsDomain B] (hpos : ¬ IsField B) :
    UnitBound x ↔ supSeminorm K x ≤ 1 :=
  ⟨sup_of_unitBound hB hpos, unitBound_of_sup hB⟩

end ScottishThirtyNine.Charts.Intrinsic
end
