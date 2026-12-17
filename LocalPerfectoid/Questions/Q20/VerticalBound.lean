module

public import LocalPerfectoid.Questions.Q20.VerticalSquare
public import LocalPerfectoid.Questions.Q20.WildRoot
import Mathlib.Tactic.Ring

/-! # A uniform estimate for the meeting of two conjugates -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Involution

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

variable {S T : Type} [CommRing S] [CommRing T] [IsIntegralPerfectoid 2 S]
    (j : S →+* T)

lemma collision {t c : S} {x : T} (hx : x ^ 2 = j t * x + j c) :
    ∃ (m : ℕ) (a : S), j (t ^ 2 + 4 * c) ∣ (x - j a) ^ m := by
  obtain ⟨D⟩ := data_of_integral 2 S
  let f := t ^ 2 + 4 * c
  let J := Ideal.span ({f} : Set S)
  let K := Ideal.span ({j f} : Set T)
  obtain ⟨a, ht, hc⟩ := scalar_lift D J.radical J.radical_isRadical t c
    (Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_refl f)))
  have hj (u : S) (hu : u ∈ J.radical) : j u ∈ K.radical := by
    obtain ⟨n, hn⟩ := hu
    refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
    rw [← map_pow]
    exact map_dvd j (Ideal.mem_span_singleton.mp hn)
  have ha : x - j a ∈ K.radical := by
    apply K.radical_isRadical
    refine ⟨2, ?_⟩
    convert K.radical.add_mem (K.radical.mul_mem_right x (hj _ ht)) (hj _ hc) using 1
    rw [map_sub, map_add, map_mul, map_pow, map_ofNat, sub_sq, hx]
    ring
  obtain ⟨m, hm⟩ := ha
  exact ⟨m, a, Ideal.mem_span_singleton.mp hm⟩

/-- Passing to a countable product first makes the exponent independent
of the coefficients and of the element satisfying the equation. -/
theorem uniform_collision :
    ∃ m : ℕ, 0 < m ∧ ∀ (t c : S) (x : T), x ^ 2 = j t * x + j c →
      ∃ a : S, j (t ^ 2 + 4 * c) ∣ (x - j a) ^ m := by
  by_contra! h
  choose t c x hx hbad using fun n : ℕ ↦ h (n + 1) n.succ_pos
  let g := j.compLeft ℕ
  have he : x ^ 2 = g t * x + g c := funext hx
  obtain ⟨m, a, b, hb⟩ := collision g he
  apply hbad m (a m)
  rw [pow_succ _ m]
  exact dvd_mul_of_dvd_left (show j (t m ^ 2 + 4 * c m) ∣ (x m - j (a m)) ^ m from
    ⟨b m, congrFun hb m⟩) _

/-- Divide a function vanishing on the branch locus by a small fractional
power of the discriminant. The last assertion will survive base change
to arbitrary reduced rings. -/
lemma divide_at (hs : SwanSeminormal T) {x f h : T} {m q : ℕ}
    (hm : 0 < m) (hq : 2 * m ≤ q) (hx : f ∣ x ^ m) (hh : f ∣ h ^ (q + 1)) :
    ∃ y : T, f * y = x * h ^ (q - 1) ∧ f ∣ y ^ (m * (q + 1)) := by
  have := reduced_of_swan hs
  let n := m * (q + 1)
  have hn : 0 < n := Nat.mul_pos hm (Nat.succ_pos _)
  have h₁ : f ^ (q + 1) ∣ x ^ n := by
    unfold n
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hx _
  have h₂ : f ^ ((q - 1) * m) ∣ (h ^ (q - 1)) ^ n := by
    unfold n
    rw [← pow_mul, ← mul_assoc, mul_comm _ (q + 1), pow_mul h]
    exact pow_dvd_pow_of_dvd hh _
  have h₃ : n + 1 ≤ (q + 1) + (q - 1) * m := by
    have he : (q - 1) * m + 2 * m = n := by
      unfold n
      rw [← add_mul, show q - 1 + 2 = q + 1 by omega, mul_comm]
    omega
  obtain ⟨a, ha⟩ := (pow_dvd_pow _ h₃).trans (show f ^ ((q + 1) + (q - 1) * m) ∣
    (x * h ^ (q - 1)) ^ n by
    rw [pow_add, mul_pow]; exact mul_dvd_mul h₁ h₂)
  obtain ⟨y, hy, hy'⟩ := hs.divide hn ha
  exact ⟨y, hy, ⟨a, hy'⟩⟩

end ScottishTwenty.Involution
end
