module
public import LocalPerfectoid.Questions.Q20.Sharp
public import LocalPerfectoid.Questions.Q20.TameFraction
public import LocalPerfectoid.Questions.Q20.TwentyPolynomial

/-! # Uniform Frobenius precision for tame powers -/

@[expose] public section
namespace ScottishTwenty.Tame
open TauCeti.Perfectoid Kummer Fourier.Deep

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] {p : ℕ} [hp : Fact p.Prime] (D : Data p S)
    (j : S →+* T) (hB : IsUnit (p : B))

omit [IsIntegrallyClosedIn T B] in
include hB in
lemma regular (e : ℕ) : IsUnit (algebraMap T B (j (D.t e))) := by
  apply isUnit_of_dvd_unit _ hB
  rw [← map_natCast (algebraMap T B), ← map_natCast j]
  exact map_dvd _ (map_dvd _ ((dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (D.t_dvd e)))

lemma unscale (d v x : T) (hd : IsUnit (algebraMap T B d))
    (hx : Good p (d ^ p * v) (d ^ p * x)) : Good p v x := by
  obtain ⟨y, hy⟩ := hx
  have hy' : d ^ p ∣ y ^ p :=
    (dvd_sub_right (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans hy)
  obtain ⟨z, rfl⟩ := (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hd).mp hy'
  rw [mul_pow, ← mul_sub] at hy
  obtain ⟨a, ha⟩ := hy
  refine ⟨z, a, ?_⟩
  apply (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
  apply ((hd.pow p).mul_right_inj).mp
  rw [← map_pow, ← map_mul, ← map_mul, ha, mul_assoc]

variable [IsIntegralPerfectoid p S] (hs : SwanSeminormal T)

include hs hB in
theorem precision {m : ℕ} (hm : 0 < m) (hmp : m.Coprime p) :
    ∃ n : ℕ, ∀ b : T, (∃ f, b ^ m = j f) → Good p (j (D.t n)) b := by
  have := reduced_of_swan hs
  obtain ⟨k, r, hk, he⟩ := indices hm hmp
  let l := 2 * k
  let q := p ^ (l + 1)
  obtain ⟨ht, hq⟩ := powers he l (Nat.lt_pow_self hp.out.one_lt).le
  let N := (q + 1) * (k * p) + 1
  let n := N + 1
  let e := n + r
  let c := j (D.t n)
  let a := j (D.t e)
  let d := j (D.t (e + 1)) ^ r
  have hd : d ^ p = a ^ r := by
    unfold d a
    rw [← pow_mul, mul_comm r, pow_mul, ← map_pow, D.roots]
  have hd' : a ^ r ∣ c := by
    have hc : c = a ^ (p ^ r) := by unfold c a e; rw [← map_pow, shift_pow]
    rw [hc]
    exact pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le
  have hc : d ^ p * c ∣ j (D.t N) := by
    rw [hd, ← D.roots N, map_pow]
    exact (mul_dvd_mul hd' (dvd_refl c)).trans (by rw [← sq]; exact pow_dvd_pow _ hp.out.two_le)
  refine ⟨n, ?_⟩
  rintro b ⟨f, hf⟩
  obtain ⟨h, hh, hh'⟩ := sharp D f e (l + 1) (Nat.succ_pos _)
  have h₁ := map_dvd j hh
  have h₂ := map_dvd j hh'
  rw [map_pow, ← hf] at h₁
  rw [map_natCast, map_sub, map_pow, map_mul, ← hf] at h₂
  obtain ⟨y, hy⟩ := fraction hs hk he ht hq b (j h) a h₁ h₂
  refine unscale (B := B) d c b (by
    unfold d
    rw [map_pow]
    exact (regular D j hB _).pow _) ⟨y, hc.trans ?_⟩
  rw [hd]
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero N hp.out.ne_zero) (regular D j hB N)).mp
  have ht' := map_dvd j (D.t_dvd N)
  rw [map_pow, map_natCast] at ht'
  exact ht'.trans (hy.trans (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt (n := N)).le))

end ScottishTwenty.Tame
end
