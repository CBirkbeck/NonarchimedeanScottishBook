module

public import LocalPerfectoid.Questions.Q37.HiddenRoot

/-! A noetherian domain with an element nonzero modulo X whose square
agrees to arbitrary order with squares of multiples of X. -/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven.Ramified

open PowerSeries Filter

def g : Series := X * mk coord

lemma D_g (i : ℕ) : D i g = X ^ (i + 1) := by
  have h : D i (mk coord) = X ^ i := by
    ext n
    simp only [coeff_D, coeff_mk, coordDeriv_coord, coeff_X_pow, eq_comm]
  simp only [g, D_mul, D_X, h, zero_mul, add_zero, pow_succ']

def orderRing := Algebra.adjoin (↥small) ({g} : Set Series)

instance : IsNoetherianRing orderRing := by
  have hi : IsIntegral (↥small) g := by
    refine IsIntegral.of_pow (n := 2) (by decide) ?_
    exact isIntegral_algebraMap (x := (⟨g ^ 2, square_mem g⟩ : small))
  have : Module.Finite (↥small) (↥orderRing) := Algebra.finite_adjoin_simple_of_isIntegral hi
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (↥small) inferInstance)

def x : orderRing := ⟨X, orderRing.algebraMap_mem ⟨X, Eventually.of_forall D_X⟩⟩
def y : orderRing := ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩

lemma D_large {a : Series} (ha : a ∈ orderRing) :
    ∀ᶠ i in atTop, X ^ (i + 1) ∣ D i a := by
  unfold orderRing at ha
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    rw [Set.mem_singleton_iff.mp hb]
    exact Eventually.of_forall fun i ↦ by rw [D_g]
  | algebraMap c =>
    filter_upwards [c.property] with i hi
    change X ^ (i + 1) ∣ D i c.val
    rw [hi]; exact dvd_zero _
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb] with i hi hj
    rw [map_add]; exact dvd_add hi hj
  | mul a b _ _ ha hb =>
    filter_upwards [ha, hb] with i hi hj
    rw [D_mul]; exact dvd_add (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_left hi _)

theorem not_dvd : ¬ x ∣ y := by
  rintro ⟨a, h⟩
  have he : g = X * a.val := congrArg Subtype.val h
  obtain ⟨i, b, hb⟩ := (D_large a.property).exists
  have ht := D_g i
  rw [he, D_mul, D_X, zero_mul, add_zero, hb, mul_left_comm] at ht
  have hu : X * b = (1 : Series) :=
    mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (ht.trans (mul_one _).symm)
  have := congrArg constantCoeff hu
  simp at this

def approx (n : ℕ) : Series := mk fun j ↦ if j < n then coord j else 0

lemma approx_mem (n : ℕ) : approx n ∈ small := by
  filter_upwards [eventually_ge_atTop n] with i hi
  ext j
  simp only [approx, coeff_D, coeff_mk, map_zero]
  split
  · rw [coordDeriv_coord, ite_eq_right (by omega)]
  · exact map_zero _

def truncation (n : ℕ) : orderRing :=
  ⟨approx n, orderRing.algebraMap_mem ⟨_, approx_mem n⟩⟩

lemma truncation_step (n : ℕ) :
    ∃ c : orderRing, truncation (n + 1) - truncation n = x ^ n * c := by
  have h : C (coord n) ∈ small := by
    filter_upwards [eventually_gt_atTop n] with i hi
    ext j
    simp only [coeff_D, coeff_C, map_zero]
    split
    · rw [coordDeriv_coord, ite_eq_right hi.ne']
    · exact map_zero _
  refine ⟨⟨_, orderRing.algebraMap_mem ⟨_, h⟩⟩, Subtype.ext ?_⟩
  change approx (n + 1) - approx n = X ^ n * C (coord n)
  ext i
  simp only [map_sub, approx, coeff_mk, coeff_mul_C, coeff_X_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · simp [h, h.trans (Nat.lt_succ_self _), h.ne]
  · simp
  · simp [h.ne', h.not_gt, Nat.not_lt.mpr h]

theorem approx_square (n : ℕ) :
    ∃ b : orderRing, (y - x * truncation n) ^ 2 = (x ^ n) ^ 2 * b := by
  have hd : X ^ n ∣ (mk coord - approx n : Series) := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp [approx, hi]
  obtain ⟨t, ht⟩ := hd
  refine ⟨⟨(X * t) ^ 2, orderRing.algebraMap_mem ⟨_, square_mem _⟩⟩, Subtype.ext ?_⟩
  change (X * mk coord - X * approx n : Series) ^ 2 = (X ^ n) ^ 2 * (X * t) ^ 2
  rw [← mul_sub, ht, mul_left_comm, mul_pow]

end ScottishThirtySeven.Ramified
