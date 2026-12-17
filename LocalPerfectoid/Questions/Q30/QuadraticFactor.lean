module
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integral

/-!
# Factors of the central polynomial in the uniform deformation

Let `L ↪ K` have characteristic `p` and contain every `p`-th power of `K`
in its image. A monic irreducible polynomial over `L` stays irreducible
or becomes the `p`-th power of a monic irreducible polynomial over `K`.
In characteristic two this leaves just a simple or a double factor.

A derivation on coefficients detects the double factor if it moves a
coefficient of the underlying monic irreducible. The test is valid even
after restriction to a larger field where that irreducible might split.
The last section clears all denominators for division in bounded degrees.
-/

@[expose] public section

noncomputable section
namespace ScottishThirty.QuadraticFactor
open Polynomial

variable {L K E : Type*} [Field L] [Field K] [Field E]

private theorem dvd_of_common_factor (ι : L →+* K) {P R : L[X]} {Q : K[X]}
    (hP : Irreducible P) (hQ : Irreducible Q)
    (h : Q ∣ P.map ι) (h' : Q ∣ R.map ι) : P ∣ R := by
  by_contra hn
  have hc := (hP.coprime_iff_not_dvd.mpr hn).map (mapRingHom ι)
  exact hQ.not_isUnit (hc.isUnit_of_dvd' h h')

/-- The exponent of the factor of an irreducible divides every positive
power for which the factor descends. -/
theorem exponent_dvd (ι : L →+* K) {P : L[X]} {Q : K[X]}
    (hP : Irreducible P) (hQ : Irreducible Q)
    {d : ℕ} (hd : d ≠ 0) (he : P.map ι = Q ^ d)
    {n : ℕ} (hn : Q ^ n ∈ (mapRingHom ι).range) : d ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz]
      exact dvd_zero d
    obtain ⟨R, hR⟩ := hn
    change R.map ι = Q ^ n at hR
    have h : P ∣ R := dvd_of_common_factor ι hP hQ
      (he.symm ▸ dvd_pow_self Q hd) (hR.symm ▸ dvd_pow_self Q hz)
    obtain ⟨S, rfl⟩ := h
    rw [Polynomial.map_mul, he] at hR
    have hle := (pow_dvd_pow_iff hQ.ne_zero hQ.not_isUnit).mp
      (show Q ^ d ∣ Q ^ n from ⟨_, hR.symm⟩)
    have hS : S.map ι = Q ^ (n - d) := by
      apply mul_left_cancel₀ (pow_ne_zero d hQ.ne_zero)
      rw [hR, ← pow_add, Nat.add_sub_of_le hle]
    have hsub := ih (n - d) (Nat.sub_lt (Nat.pos_of_ne_zero hz)
      (Nat.pos_of_ne_zero hd)) ⟨S, hS⟩
    simpa only [Nat.sub_add_cancel hle] using dvd_add hsub (dvd_refl d)

/-- Over an extension of exponent at most one, the only possible increase
in multiplicity of an irreducible is by exactly the characteristic. -/
theorem irreducible_or_pow (ι : L →+* K) {p : ℕ} [ExpChar K p]
    (hp : Nat.Prime p) (h : ∀ x : K, x ^ p ∈ ι.range)
    {P : L[X]} (hm : P.Monic) (hP : Irreducible P) :
    Irreducible (P.map ι) ∨
      ∃ Q : K[X], Q.Monic ∧ Irreducible Q ∧ P.map ι = Q ^ p := by
  have hne : ¬ IsUnit (P.map ι) := not_isUnit_of_natDegree_pos _ <|
    (hm.natDegree_map ι).symm ▸ hP.natDegree_pos
  obtain ⟨Q, hmon, hi, hd⟩ := exists_monic_irreducible_factor _ hne
  have hpow : Q ^ p ∈ (mapRingHom ι).range := by
    rw [mem_map_range, ← map_frobenius_expand p]
    intro i
    rw [coeff_map, frobenius_def]
    exact h _
  obtain ⟨R, hR⟩ := hpow
  change R.map ι = Q ^ p at hR
  have hpR := dvd_of_common_factor ι hP hi hd (hR.symm ▸ dvd_pow_self Q hp.ne_zero)
  have hpd : P.map ι ∣ Q ^ p := hR ▸ (map_dvd_map' ι).mpr hpR
  obtain ⟨d, _, ha⟩ := (dvd_prime_pow hi.prime p).mp hpd
  have he := eq_of_monic_of_associated (hm.map ι) (hmon.pow d) ha
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hne (by rw [he, pow_zero]; exact isUnit_one)
  rcases (Nat.dvd_prime hp).mp (exponent_dvd ι hP hi hd0 he ⟨R, hR⟩) with rfl | rfl
  · left
    rwa [he, pow_one]
  · exact .inr ⟨Q, hmon, hi, he⟩

/-- Apply a derivation to polynomial coefficients, fixing the variable. -/
def onCoeffs (D : Derivation ℤ K K) : Derivation ℤ K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] theorem coeff_onCoeffs (D : Derivation ℤ K K) (Q : K[X]) (i : ℕ) :
    (onCoeffs D Q).coeff i = D (Q.coeff i) := rfl

/-- A nonzero coefficient derivative of a monic polynomial has smaller degree. -/
theorem onCoeffs_eq_zero_of_dvd (D : Derivation ℤ K K) {Q : K[X]} (hm : Q.Monic)
    (hd : Q ∣ onCoeffs D Q) : onCoeffs D Q = 0 := by
  by_contra hn
  apply (natDegree_le_of_dvd hd hn).not_gt
  rw [natDegree_lt_iff_degree_lt hn, degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_onCoeffs]
  rcases hi.eq_or_lt with rfl | hi
  · rw [hm.coeff_natDegree, Derivation.map_one_eq_zero]
  · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]

private theorem dvd_onCoeffs_pow_mul (D : Derivation ℤ E E) {Q g : E[X]} (hm : Q.Monic)
    (hc : IsCoprime Q g) {m : ℕ} (hchar : (↑(m + 1) : E) ≠ 0) :
    Q ^ (m + 1) ∣ onCoeffs D (Q ^ (m + 1) * g) ↔ Q ∣ onCoeffs D Q := by
  have hu : IsUnit (↑(m + 1) : E[X]) := by
    rw [← C_eq_natCast, isUnit_C]
    exact Ne.isUnit hchar
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dvd_add_right (dvd_mul_right _ _),
    Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
  have hmul : g * (↑(m+1) * (Q ^ m * onCoeffs D Q)) =
      Q ^ m * (g * (↑(m+1) * onCoeffs D Q)) := by ac_rfl
  rw [hmul, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hm.ne_zero)]
  constructor
  · intro h
    have h' := hc.dvd_of_dvd_mul_left h
    obtain ⟨u, hu'⟩ := hu
    rw [← hu'] at h'
    exact (dvd_mul_of_dvd_right h' (↑u⁻¹ : E[X]) : Q ∣ _).trans
      (by rw [Units.inv_mul_cancel_left])
  · exact fun h ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _

/-- For a factor of exact multiplicity `m + 1` prime to the characteristic,
the coefficient derivative preserves that multiplicity precisely when the
derivation kills every coefficient of the factor. Coprimality with the
cofactor persists through restriction to a larger field. -/
theorem multiplicity_dvd_iff (ι : K →+* E) (D : Derivation ℤ E E) {Q f : K[X]}
    (hm : Q.Monic) (hi : Irreducible Q) {m : ℕ} (hchar : (↑(m + 1) : E) ≠ 0)
    (hd : Q ^ (m + 1) ∣ f) (hn : ¬ Q ^ (m + 2) ∣ f) :
    Q.map ι ^ (m + 1) ∣ onCoeffs D (f.map ι) ↔ ∀ i, D (ι (Q.coeff i)) = 0 := by
  obtain ⟨g, rfl⟩ := hd
  have hc : IsCoprime (Q.map ι) (g.map ι) := by
    apply IsCoprime.map (f := mapRingHom ι)
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    exact hn (by rw [pow_succ Q (m + 1)]; exact mul_dvd_mul_left _ h)
  rw [Polynomial.map_mul, Polynomial.map_pow,
      dvd_onCoeffs_pow_mul D (hm.map ι) hc hchar]
  constructor
  · intro h i
    have hzero := onCoeffs_eq_zero_of_dvd D (hm.map ι) h
    simpa only [coeff_onCoeffs, coeff_map, coeff_zero] using
      congrArg (fun a : E[X] ↦ a.coeff i) hzero
  · intro h
    have hzero : onCoeffs D (Q.map ι) = 0 := by
      ext i
      rw [coeff_onCoeffs, coeff_map, h, coeff_zero]
    rw [hzero]
    exact dvd_zero _

/-- The simple factor instance, including characteristic two. -/
theorem simple_dvd_iff (ι : K →+* E) (D : Derivation ℤ E E) {Q f : K[X]}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : Q ∣ f) (hn : ¬ Q ^ 2 ∣ f) :
    Q.map ι ∣ onCoeffs D (f.map ι) ↔ ∀ i, D (ι (Q.coeff i)) = 0 := by
  simpa only [zero_add, pow_one] using multiplicity_dvd_iff ι D hm hi (m := 0)
    (by simp) (by simpa only [zero_add, pow_one] using hd) hn

/-- Derivation detects a second copy of the factor when it moves a
coefficient of that factor. -/
theorem double_dvd_iff (ι : K →+* E) (D : Derivation ℤ E E) {Q f : K[X]}
    (hm : Q.Monic) (hi : Irreducible Q) (hd : Q ∣ f)
    (hne : ∃ i, D (ι (Q.coeff i)) ≠ 0) :
    Q ^ 2 ∣ f ↔ Q.map ι ∣ onCoeffs D (f.map ι) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [sq, Polynomial.map_mul, Polynomial.map_mul, mul_assoc,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · intro h
    by_contra hn
    obtain ⟨i, hi'⟩ := hne
    exact hi' ((simple_dvd_iff ι D hm hi hd hn).mp h i)

/-- If the representative of the derivative agrees modulo the factor
with the coefficient derivative, the double-factor ideal is exactly the
kernel of differentiation from the simple-factor ideal to its quotient. -/
theorem double_kernel {R : Type*} (F : R → K[X]) (d : R → R)
    (D : Derivation ℤ K K) {Q : K[X]} (hm : Q.Monic) (hi : Irreducible Q)
    (hne : ∃ i, D (Q.coeff i) ≠ 0)
    (h : ∀ x, Q ∣ F (d x) - onCoeffs D (F x)) (x : R) :
    Q ^ 2 ∣ F x ↔ Q ∣ F x ∧ Q ∣ F (d x) := by
  have hh (hd : Q ∣ F x) : Q ^ 2 ∣ F x ↔ Q ∣ onCoeffs D (F x) := by
    simpa using double_dvd_iff (RingHom.id K) D hm hi hd hne
  constructor
  · intro h₂
    have hd := (dvd_pow_self Q (by decide : 2 ≠ 0)).trans h₂
    exact ⟨hd, (dvd_sub_left ((hh hd).mp h₂)).mp (h x)⟩
  · rintro ⟨hd, hd'⟩
    exact (hh hd).mpr ((dvd_sub_right hd').mp (h x))

/-- If every member of a graph family is divisible by the monic factor
and some member is divisible only once, that factor is horizontal.
The test uses the graph equations solely on the inner coefficient field. -/
theorem horizontal_factor {I : Type*} (ι : K →+* E) (D : Derivation ℤ E E)
    {Q : K[X]} (hm : Q.Monic) (hi : Irreducible Q)
    (f : I → K[X]) (hd : ∀ j, Q ∣ f j) (hn : ∃ j, ¬ Q ^ 2 ∣ f j)
    (h : ∀ j, onCoeffs D ((f j).map ι) = 0 ∨
      ∃ k, onCoeffs D ((f j).map ι) = (f k).map ι) :
    onCoeffs D (Q.map ι) = 0 := by
  obtain ⟨j, hj⟩ := hn
  have hd' : Q.map ι ∣ onCoeffs D ((f j).map ι) := by
    rcases h j with h₀ | ⟨k, hk⟩
    · rw [h₀]
      exact dvd_zero _
    · rw [hk]
      exact Polynomial.map_dvd ι (hd k)
  ext i
  rw [coeff_onCoeffs, coeff_map, coeff_zero]
  exact (simple_dvd_iff ι D hm hi (hd j) hj).mp hd' i

/-- Dividing by a horizontal monic factor preserves every graph equation,
even if the equation holds only after restricting to the inner field. -/
theorem divide_horizontal (ι : K →+* E) (D : Derivation ℤ E E) {Q f g : K[X]}
    (hm : Q.Monic) (hQ : onCoeffs D (Q.map ι) = 0) (hf : Q ∣ f) (hg : Q ∣ g)
    (h : onCoeffs D (f.map ι) = g.map ι) :
    onCoeffs D ((f /ₘ Q).map ι) = (g /ₘ Q).map ι := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [mul_divByMonic_cancel_left a hm, mul_divByMonic_cancel_left b hm]
  rw [Polynomial.map_mul, Polynomial.map_mul, Derivation.leibniz, smul_eq_mul,
      hQ, smul_zero, add_zero] at h
  exact mul_left_cancel₀ (hm.map ι).ne_zero h

section Division

variable (R : Type*) [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem common_denominator (f : ℕ → K[X]) (d : ℕ) :
    ∃ c : R, c ≠ 0 ∧ ∀ i < d, C (algebraMap R K c) * f i ∈
      (mapRingHom (algebraMap R K)).range := by
  induction d with
  | zero => exact ⟨1, one_ne_zero, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) (f d)
    refine ⟨c * b, mul_ne_zero hc (nonZeroDivisors.ne_zero hb), fun i hi ↦ ?_⟩
    rw [_root_.map_mul, _root_.map_mul, mul_assoc]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · apply Subring.mul_mem
      · exact ⟨C c, map_C (algebraMap R K)⟩
      · refine ⟨_, h.trans ?_⟩
        rw [← smul_eq_C_mul, algebraMap_smul]
    · rw [mul_left_comm]
      exact Subring.mul_mem _ ⟨C b, map_C (algebraMap R K)⟩ (he i hi)

/-- A single denominator clears the divisor and all quotients of polynomials
of degree less than `d`. It depends only on `Q` and `d`, even for infinitely
many inputs. In prime characteristic one may raise it to the characteristic
so that every coefficient derivation annihilates it. -/
theorem division_denominator (Q : K[X]) (d : ℕ) :
    ∃ c : R, c ≠ 0 ∧ C (algebraMap R K c) * Q ∈ (mapRingHom (algebraMap R K)).range ∧
      ∀ f : R[X], f.natDegree < d →
        C (algebraMap R K c) * (f.map (algebraMap R K) /ₘ Q) ∈
          (mapRingHom (algebraMap R K)).range := by
  let M := divByMonicHom Q
  let F := fun n ↦ if n = d then Q else M (X ^ n)
  obtain ⟨c, hc, h⟩ := common_denominator R F (d + 1)
  refine ⟨c, hc, by simpa [F] using h d (Nat.lt_succ_self _), fun f hf ↦ ?_⟩
  have he : f.map (algebraMap R K) =
      ∑ n ∈ Finset.range d, algebraMap R K (f.coeff n) • X ^ n := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, smul_eq_C_mul]
  change C _ * M (f.map _) ∈ _
  rw [he, _root_.map_sum, Finset.mul_sum]
  apply Subring.sum_mem
  intro n hn
  have hlt := Finset.mem_range.mp hn
  have ht := h n (Nat.lt_succ_of_lt hlt)
  simp only [F, ite_eq_right hlt.ne] at ht
  rw [map_smul, smul_eq_C_mul, mul_left_comm]
  exact Subring.mul_mem _ ⟨C (f.coeff n), map_C (algebraMap R K)⟩ ht

end Division

end ScottishThirty.QuadraticFactor
