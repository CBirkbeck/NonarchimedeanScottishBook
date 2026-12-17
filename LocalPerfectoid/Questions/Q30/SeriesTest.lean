module

public import LocalPerfectoid.Questions.Q30.RangeChart
public import LocalPerfectoid.Questions.Q30.Saturated

/-!
# Coefficient tests in extra formal variables

The root degree bound and the paired equations can be imposed either
one coefficient at a time or over a multivariate formal power series
ring. The derivative in the latter description acts on coefficients
and leaves all the extra variables fixed.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii

def mvOp (n : ℕ) {A : Type} [CommRing A] (d : A →+ A) :
    MvPowerSeries (Fin n) A →+ MvPowerSeries (Fin n) A where
  toFun x j := d (MvPowerSeries.coeff j x)
  map_zero' := funext fun _ ↦ map_zero d
  map_add' x y := funext fun j ↦ map_add d (MvPowerSeries.coeff j x) (MvPowerSeries.coeff j y)

@[simp] theorem coeff_mvOp (n : ℕ) {A : Type} [CommRing A] (d : A →+ A)
    (x : MvPowerSeries (Fin n) A) (j : Fin n →₀ ℕ) :
    MvPowerSeries.coeff j (mvOp n d x) = d (MvPowerSeries.coeff j x) := rfl

theorem mvOp_rule (n : ℕ) {A : Type} [CommRing A] (d : A →+ A)
    (hd : ∀ x y, d (x*y) = x * d y + y * d x) (x y : MvPowerSeries (Fin n) A) :
    mvOp n d (x*y) = x * mvOp n d y + y * mvOp n d x := by
  apply MvPowerSeries.ext
  intro j
  rw [mul_comm y, coeff_mvOp, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul]
  simp only [map_sum,hd,coeff_mvOp,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

variable {A F : Type} [CommRing A] [Field F] {n : ℕ}

theorem mv_low (d : ℕ → A →+ A) (k : ℕ) (x : MvPowerSeries (Fin n) A) :
    (∀ j, Low d k (MvPowerSeries.coeff j x)) ↔ Low (fun i ↦ mvOp n (d i)) k x := by
  induction k generalizing x with
  | zero =>
    simp only [Low]
    constructor
    · intro h
      exact MvPowerSeries.ext fun j ↦ (h j).trans (map_zero (MvPowerSeries.coeff j)).symm
    rintro rfl j
    exact map_zero _
  | succ k ih =>
    simp only [Low, ← ih, coeff_mvOp]
    exact forall_comm

theorem mv_along (v d : A →+ A) (z : A) (x : ℕ → MvPowerSeries (Fin n) A) :
    (∀ j, Along v d z (fun k ↦ MvPowerSeries.coeff j (x k))) ↔
      Along (mvOp n v) (mvOp n d) (MvPowerSeries.C z) x := by
  constructor
  · intro h
    constructor
    · apply MvPowerSeries.ext
      intro j
      rw [coeff_mvOp,map_zero]
      exact (h j).1
    intro k
    apply MvPowerSeries.ext
    intro j
    rw [coeff_mvOp,MvPowerSeries.coeff_C_mul,coeff_mvOp]
    exact (h j).2 k
  intro h j
  constructor
  · simpa only [coeff_mvOp,map_zero] using congrArg (MvPowerSeries.coeff j) h.1
  intro k
  simpa only [coeff_mvOp,MvPowerSeries.coeff_C_mul] using congrArg (MvPowerSeries.coeff j) (h.2 k)

theorem mv_test (t : ℝ) (x : ℕ → MvPowerSeries (Fin n) (Fibre F t)) :
    (∀ j, Test t (fun k ↦ MvPowerSeries.coeff j (x k))) ↔
      ((∀ k, Low (fun i ↦ mvOp n (rootOp t i)) (k+1) (x k)) ∧
        ∀ i (hi : t ≤ s i), Along (mvOp n (rootOp t i)) (mvOp n (δ i hi))
          (MvPowerSeries.C (term (1,0) 1)) x) := by
  constructor
  · intro h
    exact ⟨fun k ↦ (mv_low _ _ _).mp fun j ↦ (h j).1 k,
      fun i hi ↦ (mv_along _ _ _ _).mp fun j ↦ (h j).2 i hi⟩
  intro h j
  exact ⟨fun k ↦ (mv_low _ _ _).mpr (h.1 k) j,
    fun i hi ↦ (mv_along _ _ _ _).mpr (h.2 i hi) j⟩

end ScottishThirty.Deformation.Range
end
