module
public import LocalPerfectoid.Questions.Q20.WildError
import Mathlib.Tactic.Ring

/-! # Wild quadratic congruences from an almost invariant element -/

@[expose] public section
namespace ScottishTwenty.Wild
open Kummer

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] (D : Data 2 S) (j : S →+* T) (hB : IsUnit (2 : B))

omit [IsIntegrallyClosedIn T B] in
lemma root_dvd (n : ℕ) : j (D.t n) ∣ 2 := by
  have h := map_dvd j ((dvd_pow_self _ (pow_ne_zero n (by decide : 2 ≠ 0))).trans (D.t_dvd n))
  rwa [map_natCast, Nat.cast_ofNat] at h

include hB in
lemma root_small {x : T} {d n : ℕ} (hd : d ≤ 2 ^ n) (hx : (2 : T) ∣ x ^ d) :
    j (D.t n) ∣ x := by
  have h := Tame.regular D j (show IsUnit ((2 : ℕ) : B) by simpa using hB) n
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero n (by decide : 2 ≠ 0)) h).mp
  have hh := map_dvd j (D.t_dvd n)
  rw [map_pow, map_natCast, Nat.cast_ofNat] at hh
  exact hh.trans (hx.trans (pow_dvd_pow _ hd))

omit [IsIntegrallyClosedIn T B] in
lemma base_good (n : ℕ) (x : S) : Good 2 (j (D.t n)) (j x) := by
  obtain ⟨b, hb⟩ := D.surj x
  have h := map_dvd j hb
  rw [map_natCast, Nat.cast_ofNat, map_sub, map_pow] at h
  exact ⟨_, (root_dvd D j n).trans h⟩

include hB in
lemma approx_good (x : T) (c : S) (hc : j (D.t 5) ∣ x ^ 2 - j c) :
    Good 2 (j (D.t 6)) x := by
  obtain ⟨b₀, hb₀⟩ := D.surj c
  let b := j b₀
  have hb : j (D.t 5) ∣ j c - b ^ 2 := by
    have h := map_dvd j hb₀
    rw [map_natCast, Nat.cast_ofNat, map_sub, map_pow] at h
    exact (root_dvd D j 5).trans h
  have he : j (D.t 5) ∣ (x - b) ^ 2 := by
    have hv : j (D.t 5) ∣ x ^ 2 - b ^ 2 := by simpa using dvd_add hc hb
    have hu := dvd_mul_of_dvd_left (root_dvd D j 5) (b * (b - x))
    convert dvd_add hv hu using 1
    ring
  have hx : j (D.t 6) ∣ x - b := by
    have hr := Tame.regular D j (show IsUnit ((2 : ℕ) : B) by simpa using hB) 6
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (by decide : 2 ≠ 0) hr).mp
    rw [← map_pow, D.roots 5]
    exact he
  obtain ⟨b₁, hb₁⟩ := base_good D j 6 b₀
  exact ⟨b₁, by simpa [b] using dvd_add hx hb₁⟩

end ScottishTwenty.Wild
end
