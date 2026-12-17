module

public import LocalPerfectoid.Questions.Q30.MonicMap
public import LocalPerfectoid.Questions.Q30.Shifted

/-!
# Projecting an ordinary remainder onto the shifted coefficients

The large disc representative can be reduced modulo P before passing to
the fraction field. Each continuous scalar projection then gives the
shifted univariate remainder modulo P. The shifts can be unbounded.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc

variable {R S : Type} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S]

@[simp] theorem poly_X : poly (Polynomial.X : Polynomial R) = X := by
  apply ext
  intro n
  simp [Polynomial.coeff_X, eq_comm]

namespace IntegralMonic

variable [NormOneClass R] [CompleteSpace R] {P : Polynomial R} (h : IntegralMonic P)

theorem rem_poly (Q : Polynomial R) : h.rem (poly Q) = Q %ₘ P := by
  let : Nontrivial R := h.distinguished.nontrivial
  have hd := Polynomial.degree_modByMonic_lt Q h.monic
  rw [Polynomial.degree_eq_natDegree h.monic.ne_zero] at hd
  have hr : ∀ i, P.natDegree ≤ i → entry i (poly (Q %ₘ P)) = 0 := by
    intro i hi
    rw [entry_poly]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hd.trans_le (WithBot.coe_le_coe.mpr hi))
  have he : poly P * poly (Q /ₘ P) + poly (Q %ₘ P) = poly Q := by
    rw [← map_mul, ← map_add, add_comm, Polynomial.modByMonic_add_div]
  ext i
  simpa using congrArg (entry i) (h.unique hr he).2

theorem rem_shift (f : Series R) (n : ℕ) :
    h.rem (X ^ n * f) = (Polynomial.X ^ n * h.rem f) %ₘ P := by
  rw [← h.rem_poly, h.rem_eq_iff, map_mul, map_pow, poly_X, ← mul_sub]
  apply dvd_mul_of_dvd_right
  rw [← h.rem_eq_iff, h.rem_poly_of_degree_lt (h.degree_rem f)]

theorem dvd_shift (f : Series R) (n : ℕ) :
    P ∣ h.rem (X ^ n * f) - Polynomial.X ^ n * h.rem f := by
  rw [h.rem_shift, Polynomial.modByMonic_eq_sub_mul_div]
  exact ⟨-((Polynomial.X ^ n * h.rem f) /ₘ P), by rw [mul_neg, sub_right_comm, sub_self, zero_sub]⟩

variable [NormOneClass S] [CompleteSpace S]

theorem project_rem (e : R →+* S) (he : ∀ x, ‖e x‖ ≤ ‖x‖)
    (D : S →+ R) (hc : Continuous D)
    (hd : ∀ a x, D (e a * x) = a * D x) (F : Series S) (k : ℕ) :
    D (((h.map e he).rem F).coeff k) = (h.rem (coeffOp D hc F)).coeff k := by
  let : Nontrivial S := (h.map e he).distinguished.nontrivial
  obtain ⟨_, b⟩ := (h.map e he).natural h (h.monic.natDegree_map e).symm D hc
    (by intro i x; rw [Polynomial.coeff_map, hd]) F
  simpa using congrArg (entry k) b.symm

open Deformation

/-- Test an arbitrary monic factor over the scalar field on the
unshifted disc remainders. The field maps `l` extend the scalar
projections `D` on ordinary annulus coefficients. -/
theorem dvd_iff_shifted {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (e : R →+* S) (he : ∀ x, ‖e x‖ ≤ ‖x‖) (a : R →+* K) (b : S →+* E)
    (D : ι → S →+ R) (hc : ∀ i, Continuous (D i))
    (hd : ∀ i r x, D i (e r * x) = r * D i x)
    (l : ι → E →ₗ[K] K) (hl : ∀ i x, l i (b x) = a (D i x))
    (sep : ∀ x, (∀ i, l i x = 0) → x = 0)
    {W : Polynomial K} (hw : W.Monic) (hx : IsCoprime W Polynomial.X)
    (hp : W ∣ P.map a)
    (F : Series S) (f : ι → Series R) (n : ι → ℕ)
    (hf : ∀ i, coeffOp (D i) (hc i) F = X ^ n i * f i) :
    W.map (algebraMap K E) ∣ ((h.map e he).rem F).map b ↔
      ∀ i, W ∣ (h.rem (f i)).map a := by
  refine Deformation.dvd_iff_shifted l sep hw hx hp _ _ n ?_
  intro i
  have hm : project (l i) (((h.map e he).rem F).map b) =
      (h.rem (X ^ n i * f i)).map a := by
    ext k
    rw [coeff_project, Polynomial.coeff_map, hl, h.project_rem e he _ (hc i) (hd i), hf,
      Polynomial.coeff_map]
  rw [hm]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using
    Polynomial.map_dvd a (h.dvd_shift (f i) (n i))

end IntegralMonic
end ScottishThirty.Disc
end
