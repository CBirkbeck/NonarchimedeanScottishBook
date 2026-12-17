module
public import LocalPerfectoid.Questions.Q20.Kummer

/-! # Cancelling one scale from a lifted Frobenius congruence -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Data
variable {S T B : Type*} [CommRing S] [CommRing T] [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] {p : ℕ} [hp : Fact p.Prime] (D : Data p S)
    (j : S →+* T) (hB : IsUnit (p : B))

include hB in
theorem unscale (hs : ∀ x : T, Good p (p : T) (j (D.t 1) * x)) (x : T) : Good p (p : T) x := by
  let c := j (D.t 1)
  let d := j (D.t 2)
  let ε := j D.e.val
  have he : (p : T) = ε * c ^ p := by
    change _ = j D.e.val * j (D.t 1) ^ p
    rw [← map_pow, D.roots, ← map_mul, ← D.base, map_natCast]
  have hd : d ^ p = c := by
    change j (D.t 2) ^ p = _
    rw [← map_pow, D.roots]
  have hc : IsUnit (algebraMap T B c) := by
    rw [← map_natCast (algebraMap T B), he, map_mul, map_pow] at hB
    exact (isUnit_pow_iff hp.out.ne_zero).mp (isUnit_of_mul_isUnit_right hB)
  have hreg {a b : T} (h : c * a = c * b) : a = b := by
    apply (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
    apply hc.mul_right_inj.mp
    rw [← map_mul, ← map_mul, h]
  have h (x : T) : Good p c x := by
    obtain ⟨y, hy⟩ := hs x
    change (p : T) ∣ c * x - y ^ p at hy
    have hy' : c ^ 2 ∣ c * x - y ^ p :=
      ((pow_dvd_pow _ hp.out.two_le).trans (by rw [he]; exact dvd_mul_left _ _)).trans hy
    have hd' : IsUnit (algebraMap T B d) := by
      rw [← hd, map_pow] at hc
      exact (isUnit_pow_iff hp.out.ne_zero).mp hc
    have hdy : d ∣ y := by
      apply (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hd').mp
      rw [hd]
      exact (dvd_sub_right (dvd_mul_right _ _)).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hy')
    obtain ⟨z, rfl⟩ := hdy
    rw [mul_pow, hd, ← mul_sub, sq] at hy'
    obtain ⟨a, ha⟩ := hy'
    rw [mul_assoc] at ha
    exact ⟨z, a, hreg ha⟩
  obtain ⟨y, hy⟩ := good_lift hp.out hd (by rw [he]; exact dvd_mul_left _ _) h x
  refine ⟨y, dvd_trans ?_ hy⟩
  rw [he]
  exact (mul_dvd_mul ((D.e.isUnit.map j).dvd (a := 1)) (dvd_refl (c ^ p))).trans (by rw [one_mul])

end ScottishTwenty.Kummer.Data
end
