module
public import LocalPerfectoid.Questions.Q20.ScalarContent

/-! # Squaring a principal ideal's adic closure -/

@[expose] public section
namespace ScottishTwenty.Content

/-- In an adically complete ring, the square of any element of the closure
of a principal ideal lies in that ideal. The sequence of quotients need
not converge. Multiplying their squares by the generator restores the
Cauchy property. -/
theorem power_closure_of_adic {S : Type} [CommRing S] {r : S}
    [IsAdicComplete (Ideal.span {r}) S] {d x : S}
    (h : ∀ n : ℕ, ∃ y : S, r ^ n ∣ x - d * y) : d ∣ x ^ 2 := by
  choose y hy using h
  let I := Ideal.span {r}
  let z (n : ℕ) := d * (y n) ^ 2
  have hc {m n : ℕ} (hmn : m ≤ n) : z m ≡ z n [SMOD (I ^ m • ⊤ : Ideal S)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have he : r ^ m ∣ d * y m - d * y n := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub ((pow_dvd_pow r hmn).trans (hy n)) (hy m)
    rw [show z m - z n = (d * y m - d * y n) * (y m + y n) by unfold z; ring]
    exact dvd_mul_of_dvd_left he _
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) z hc
  refine ⟨L, (IsHausdorff.eq_iff_smodEq (I := I)).mpr ?_⟩
  intro n
  have h₁ := hL n
  unfold I at h₁ ⊢
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h₁ ⊢
  rw [show x ^ 2 - d * L = (x - d * y n) * (x + d * y n) + d * (z n - L) by unfold z; ring]
  exact dvd_add (dvd_mul_of_dvd_left (hy n) _) (dvd_mul_of_dvd_right h₁ _)

theorem power_closure {S : Type} [CommRing S] {p : ℕ} [Fact p.Prime]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p S] {d x : S}
    (h : ∀ n : ℕ, ∃ y : S, (p : S) ^ n ∣ x - d * y) : d ∣ x ^ 2 :=
  power_closure_of_adic h

end ScottishTwenty.Content
