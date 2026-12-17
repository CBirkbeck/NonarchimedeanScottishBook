module
public import LocalPerfectoid.Questions.Q20.TameTrace

/-! # Comparing Fourier components across geometric points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Function Finset

variable {m : ℕ} {R K : Type} [CommRing R] [Field K]
    (z : R) (hw : z ^ m = 1)
    (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)

include hw hz in
lemma primitive_image (hu : IsUnit (m : R)) (f : R →+* K) : IsPrimitiveRoot (f z) m := by
  refine ⟨by rw [← map_pow, hw, map_one], ?_⟩
  intro i hi
  by_contra h
  have he := congrArg f (hz i)
  rw [ite_eq_right h, map_zero, map_sum] at he
  simp only [map_pow, hi, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at he
  exact (hu.map f).ne_zero ((map_natCast f m).trans he)

lemma permute [NeZero m] {z w a b : K} (hz : IsPrimitiveRoot z m)
    (hw : IsPrimitiveRoot w m) (hab : a ^ m = b ^ m) :
    ∃ (u : K) (e : Fin m → Fin m), u ^ m = 1 ∧ a = u * b ∧ Bijective e ∧
      ∀ i, w ^ (e i).val = z ^ i.val * u := by
  obtain ⟨u, hu, he⟩ : ∃ u : K, u ^ m = 1 ∧ a = u * b := by
    by_cases hb : b = 0
    · rw [hb, zero_pow (NeZero.ne m)] at hab
      exact ⟨1, one_pow _, by rw [hb, mul_zero]; exact eq_zero_of_pow_eq_zero hab⟩
    exact ⟨a / b, by rw [div_pow, hab, div_self (pow_ne_zero _ hb)], (div_mul_cancel₀ _ hb).symm⟩
  have h (i : Fin m) : ∃ j : Fin m, w ^ j.val = z ^ i.val * u := by
    obtain ⟨k, hk, hk'⟩ := hw.eq_pow_of_pow_eq_one (ξ := z ^ i.val * u) (by
      rw [mul_pow, hu, pow_right_comm, hz.pow_eq_one, one_pow, mul_one])
    exact ⟨⟨k, hk⟩, hk'⟩
  choose e h' using h
  refine ⟨u, e, hu, he, (Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, rfl⟩, h'⟩
  intro i j hij
  have hne : u ≠ 0 := fun h ↦ by rw [h, zero_pow (NeZero.ne m)] at hu; exact zero_ne_one hu
  apply Fin.ext
  apply hz.pow_inj i.isLt j.isLt
  apply mul_right_cancel₀ hne
  rw [← h', ← h', hij]

lemma moment_eq [NeZero m] {z w a b : K} (hz : IsPrimitiveRoot z m)
    (hw : IsPrimitiveRoot w m) (hab : a ^ m = b ^ m) (v t : Fin m → K)
    (he : ∀ i j, z ^ i.val * a = w ^ j.val * b → v i = t j) (k : ℕ) :
    (∑ i, (z ^ i.val) ^ k * v i) ^ m = (∑ j, (w ^ j.val) ^ k * t j) ^ m := by
  obtain ⟨u, e, hu, rfl, he', hw'⟩ := permute hz hw hab
  have h : (∑ j, (w ^ j.val) ^ k * t j) = (∑ i, (z ^ i.val) ^ k * v i) * u ^ k := by
    rw [sum_mul]
    symm
    apply Fintype.sum_bijective e he'
    intro i
    rw [he i (e i) (by rw [hw', mul_assoc]), hw', mul_pow, mul_right_comm]
  rw [h, mul_pow, pow_right_comm u, hu, one_pow, mul_one]

end ScottishTwenty.Tame
end
