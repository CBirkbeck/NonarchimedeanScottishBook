module
public import LocalPerfectoid.Questions.Q20.ContentOrders

/-! # Dividing one factor of a controlled product -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    {d x y : S} {v : T} {n r M : ℕ}

local notation "j" => algebraMap S T

lemma scalar_multiple (l : T →ₗ[S] S) (hv : j d ∣ j y * v) : d ∣ y * l v := by
  obtain ⟨u, hu⟩ := hv
  have he := congrArg l hu
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  exact ⟨_, he⟩

variable (hs : SwanSeminormal T) (hn : 0 < n) (hv : algebraMap S T d ∣ v ^ n) (l : T →ₗ[S] S)

include hs hn hv in
/-- A fraction r/(r+1) of the order of x can be spent on the denominator.
Only the complementary fraction is needed for the approximation. -/
lemma coefficient_divide (hM : 0 < M) (hr : 2 * n ≤ r + 1)
    (hx : OrderCut d (r * M) ((r + 1) * M) x) (hy : x ^ r ∣ y ^ (r + 1)) : d ∣ y * l v := by
  have : IsReduced T := reduced_of_swan hs
  have hr' : 0 < r := by omega
  obtain ⟨m, hm, hx⟩ := hx
  let k := (r + 1) * M * m
  have hk : 0 < k := by unfold k; positivity
  have hh : d ^ ((r * M * m + 1) * r) ∣ y ^ ((r + 1) * k) := by
    rw [pow_mul, pow_mul y]
    apply (pow_dvd_pow_of_dvd hx r).trans
    rw [pow_right_comm]
    exact pow_dvd_pow_of_dvd hy k
  have he : (r + 1) * k * n + 1 ≤ (r * M * m + 1) * r * n + (r + 1) * k := by
    have hle := Nat.mul_le_mul_right ((r + 1) * M * m) hr
    have hp := Nat.mul_pos hr' hn
    unfold k
    nlinarith [Nat.zero_le (n * M * m)]
  have hd : j d ^ ((r + 1) * k * n + 1) ∣ (j y * v) ^ ((r + 1) * k * n) := by
    apply (pow_dvd_pow _ he).trans
    rw [pow_add, mul_pow]
    apply mul_dvd_mul
    · rw [pow_mul, pow_mul (j y) _ n, ← map_pow j d, ← map_pow j y]
      exact pow_dvd_pow_of_dvd (map_dvd j hh) n
    · rw [mul_comm _ n, pow_mul v]
      exact pow_dvd_pow_of_dvd hv _
  obtain ⟨a, ha⟩ := hd
  obtain ⟨w, hw, _⟩ := hs.divide (by positivity : 0 < (r + 1) * k * n) ha
  exact scalar_multiple l ⟨w, hw.symm⟩

include hs in
lemma divide_image {b : ℕ} (h : OrderCut d 1 b x) : d ∣ x ^ b * l v := by
  have : IsReduced T := reduced_of_swan hs
  obtain ⟨m, hm, h⟩ := h
  rw [one_mul, pow_mul] at h
  have hh := map_dvd j h
  rw [map_pow, map_pow] at hh
  obtain ⟨a, ha⟩ := hh
  obtain ⟨w, hw, _⟩ := hs.divide hm ha
  exact scalar_multiple l (dvd_mul_of_dvd_left ⟨w, hw.symm⟩ _)

end ScottishTwenty.Content
end
