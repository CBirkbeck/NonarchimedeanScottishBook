module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Divisibility of a shifted family

On an annulus with coefficients in the larger field, projection onto the
square-free basis elements of the coefficient field separates points. We
can test divisibility after projecting, even when the shifts by powers of
X are unbounded. Only the remainder modulo the monic polynomial is used.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Deformation
open Polynomial
variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Apply a coordinate map coefficientwise. -/
def project (l : E →ₗ[K] K) : E[X] →ₗ[K] K[X] :=
  PolynomialModule.equivPolynomial.toLinearMap.comp
    ((PolynomialModule.map K l).comp PolynomialModule.equivPolynomial.symm.toLinearMap)

@[simp]
theorem coeff_project (l : E →ₗ[K] K) (f : E[X]) (n : ℕ) :
    (project l f).coeff n = l (f.coeff n) := rfl

theorem project_mul (l : E →ₗ[K] K) (w : K[X]) (f : E[X]) :
    project l (w.map (algebraMap K E) * f) = w * project l f := by
  ext n
  rw [coeff_project, coeff_mul, map_sum, coeff_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, coeff_project, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem project_mod (l : E →ₗ[K] K) {w : K[X]} (hw : w.Monic) (f : E[X]) :
    project l (f %ₘ w.map (algebraMap K E)) = project l f %ₘ w := by
  let v := w.map (algebraMap K E)
  have he : project l (f %ₘ v) + w * project l (f /ₘ v) = project l f := by
    rw [← project_mul, ← map_add]
    exact congrArg (project l) (modByMonic_add_div f v)
  apply Eq.symm
  refine (div_modByMonic_unique _ _ hw ⟨he,?_⟩).2
  have hd : (project l (f %ₘ v)).degree ≤ (f %ₘ v).degree := by
    apply (degree_le_iff_coeff_zero ..).mpr
    intro i hi
    rw [coeff_project, coeff_eq_zero_of_degree_lt hi, map_zero]
  have ht := degree_modByMonic_lt f (hw.map (algebraMap K E))
  rw [degree_map_eq_of_injective (algebraMap K E).injective] at ht
  exact hd.trans_lt ht

theorem dvd_iff_project (l : ι → E →ₗ[K] K)
    (sep : ∀ x, (∀ i, l i x = 0) → x = 0) {w : K[X]} (hw : w.Monic) (f : E[X]) :
    w.map (algebraMap K E) ∣ f ↔ ∀ i, w ∣ project (l i) f := by
  rw [← modByMonic_eq_zero_iff_dvd (hw.map _)]
  simp_rw [← modByMonic_eq_zero_iff_dvd hw, ← project_mod _ hw f]
  constructor
  · intro h i
    rw [h, map_zero]
  intro h
  ext n
  rw [coeff_zero]
  apply sep
  intro i
  rw [← coeff_project, h, coeff_zero]

/-- The coordinates of the single polynomial representative need only
agree with the shifted family modulo P. The exponent function may have
infinite range and no bounded division by X is needed. -/
theorem dvd_iff_shifted (l : ι → E →ₗ[K] K)
    (sep : ∀ x, (∀ i, l i x = 0) → x = 0) {w P : K[X]} (hw : w.Monic)
    (hc : IsCoprime w X) (hp : w ∣ P) (f : E[X]) (a : ι → K[X]) (n : ι → ℕ)
    (h : ∀ i, P ∣ project (l i) f - X ^ n i * a i) :
    w.map (algebraMap K E) ∣ f ↔ ∀ i, w ∣ a i := by
  rw [dvd_iff_project l sep hw]
  apply forall_congr'
  intro i
  exact ⟨fun hi ↦ hc.pow_right.dvd_of_dvd_mul_left
    ((dvd_sub_right hi).mp (hp.trans (h i))),
    fun hi ↦ (dvd_sub_left (dvd_mul_of_dvd_right hi _)).mp (hp.trans (h i))⟩

end ScottishThirty.Deformation
end
