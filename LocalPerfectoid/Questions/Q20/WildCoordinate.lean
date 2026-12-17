module
public import LocalPerfectoid.Questions.Q20.WildRoot
import Mathlib.Tactic.Ring

/-! # Dividing the cyclotomic parameter and translating a ramified root -/

@[expose] public section
namespace ScottishTwenty.Branch
open TauCeti.Perfectoid Kummer

variable {S T A B : Type} [CommRing S] [CommRing A] [CommRing T] [CommRing B]
    [Algebra S A] [IsIntegrallyClosedIn S A] [Algebra T B] [IsIntegrallyClosedIn T B]
    {p : ℕ} [hp : Fact p.Prime] (D : Data p S) (j : S →+* T)

lemma cancel {L x y : T} (hu : IsUnit (algebraMap T B L)) (he : L * x = L * y) : x = y := by
  apply (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
  apply hu.mul_right_inj.mp
  rw [← map_mul, ← map_mul, he]

lemma parameter (hA : IsUnit (p : A)) {ζ : S} (hζ : Associated ((ζ - 1) ^ (p - 1)) (p : S))
    (n : ℕ) : ∃ r : S, ζ - 1 = scale D.t n * r ∧ r ∣ D.t n := by
  let L := scale D.t n
  have hu : IsUnit (algebraMap S A L) := D.unit_scale hp.out _ hA n
  have hn : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  have hv : (p : S) = L ^ (p - 1) * (D.e.val * D.t n) := by rw [D.relation hp.out n, mul_left_comm]
  have hl : L ^ (p - 1) ∣ (ζ - 1) ^ (p - 1) :=
    (show L ^ (p - 1) ∣ (p : S) by rw [hv]; exact dvd_mul_right ..).trans hζ.symm.dvd
  obtain ⟨r, hr⟩ := (IsIntegrallyClosedIn.pow_dvd_pow_iff hn hu).mp hl
  refine ⟨r, hr, ?_⟩
  obtain ⟨c, hc⟩ := hζ.dvd
  rw [hv, hr, mul_pow, mul_assoc] at hc
  have he := cancel (B := A) (by rw [map_pow]; exact hu.pow _) hc
  apply (D.e.isUnit.dvd_mul_left).mp
  exact (dvd_pow_self r hn).trans ⟨c, he⟩

lemma translate (hB : IsUnit (p : B)) (n : ℕ) {d : T} {u : S} (hd : d ^ p = j u) :
    ∃ a : S, ∃ z : T, d = j a + j (scale D.t n) * z := by
  obtain ⟨a, c, ha⟩ := D.approx hp.out u n
  let L := scale D.t n
  let i := algebraMap T B
  have hu : IsUnit (i (j L)) := D.unit_scale hp.out (i.comp j) hB n
  obtain ⟨z, hz⟩ := hu.dvd (a := i (d - j a))
  have he : i d = i (j a) + i (j L) * z := by rw [← hz, map_sub, add_sub_cancel]
  have h : (p : T) = (j L) ^ (p - 1) * j (D.e.val * D.t n) := by
    rw [← map_pow, ← map_mul, ← map_natCast j, D.relation hp.out n, mul_left_comm]
  have hi : IsIntegral T z := by
    apply Data.scaled_integral i (a := j a) (c := j c) hu h _ hp.out
    rw [← he, ← map_pow, hd, ha, map_add, map_mul, map_pow, map_pow]
  obtain ⟨b, hb⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  refine ⟨a, b, ?_⟩
  apply (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
  rw [map_add, map_mul, hb]
  exact he

end ScottishTwenty.Branch
end
