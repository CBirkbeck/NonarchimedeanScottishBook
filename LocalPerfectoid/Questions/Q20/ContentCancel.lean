module
public import LocalPerfectoid.Questions.Q20.PowerClosure
public import LocalPerfectoid.Questions.Q20.ScalarContent

/-! # Cancellation on the support of a scalar coefficient -/

@[expose] public section
namespace ScottishTwenty.Content

lemma clear_support {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [IsReduced T]
    {d : S} {v : T} {n : ℕ} (hn : 0 < n) (hv : algebraMap S T d ∣ v ^ n)
    (l : T →ₗ[S] S) {a b : S} (h : d * a = d * b) : l v * a = l v * b := by
  have hd : d * (a - b) = 0 := by rw [mul_sub, h, sub_self]
  have hz : (a - b) • v = 0 := by
    apply IsReduced.eq_zero
    refine ⟨n, ?_⟩
    obtain ⟨t, ht⟩ := hv
    obtain ⟨u, hu⟩ := (dvd_pow_self (a - b) hn.ne')
    rw [Algebra.smul_def, mul_pow, ← map_pow, hu, ht, map_mul,
      mul_mul_mul_comm, ← map_mul, mul_comm (a - b), hd, map_zero, zero_mul]
  have hh := congrArg l hz
  rw [map_smul, map_zero, smul_eq_mul, mul_comm, mul_sub, sub_eq_zero] at hh
  exact hh

lemma close_power {S : Type} [CommRing S] {p : ℕ} [Fact p.Prime]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p S] {d x : S} {n : ℕ}
    (h : ∀ m : ℕ, ∃ y : S, (p : S) ^ m ∣ x - y ∧ d ∣ y ^ n) : d ∣ (x ^ n) ^ 2 := by
  apply power_closure (p := p)
  intro m
  obtain ⟨y, hy, z, hz⟩ := h m
  exact ⟨z, by rw [← hz]; exact hy.trans (sub_dvd_pow_sub_pow _ _ _)⟩

end ScottishTwenty.Content
