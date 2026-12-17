module
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
public import Mathlib.RingTheory.Invariant.Basic

/-! # Swan seminormality in reduced characteristic-p quotients -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail

variable {p : ℕ} [hp : Fact p.Prime] {S T Q : Type} [CommRing S] [CommRing T]
    [CommRing Q] [IsReduced Q]

theorem reduced_swan (hz : (p : Q) = 0) (h : ∀ x : Q, ∃ y, y ^ p = x) :
    SwanSeminormal Q := by
  cases subsingleton_or_nontrivial Q with
  | inl h => exact fun _ _ _ ↦ ⟨0, h.elim _ _, h.elim _ _⟩
  | inr h' =>
    have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
    have hex : ∃ a b : ℕ, 2 * a + 3 * b = p := by
      have := hp.out.two_le
      by_cases he : p%2 = 0
      · exact ⟨p / 2, 0, by omega⟩
      exact ⟨p / 2 - 1, 1, by omega⟩
    obtain ⟨a, b, hab⟩ := hex
    intro x y he
    obtain ⟨v, hv⟩ := h (x ^ a * y ^ b)
    refine ⟨v, frobenius_inj _ p ?_, frobenius_inj _ p ?_⟩
    · change (v ^ 2) ^ p = x ^ p
      rw [pow_right_comm, hv, mul_pow, pow_right_comm y, ← he, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg (x ^ ·) (by omega)
    · change (v ^ 3) ^ p = y ^ p
      rw [pow_right_comm, hv, mul_pow, pow_right_comm x, he, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg (y ^ ·) (by omega)

/-- In a reduced characteristic-p quotient of an integral extension of a
ring with surjective Frobenius modulo p, the Swan condition gives all roots. -/
theorem reduced_roots [Algebra S T] [Algebra.IsIntegral S T] (hz : (p : Q) = 0)
    (f : T →+* Q) (hf : Function.Surjective f) (hs : ∀ a : S, ∃ b : S, (p : S) ∣ a - b ^ p)
    (h : SwanSeminormal Q) : ∀ x : Q, ∃ y, y ^ p = x := by
  cases subsingleton_or_nontrivial Q with
  | inl h => exact fun _ ↦ ⟨0, h.elim _ _⟩
  | inr h' =>
    let r := f.comp (algebraMap S T)
    let R := r.range
    have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
      (Subtype.ext (by rw [Subring.coe_natCast, hz, Subring.coe_zero]))
    have : PerfectRing R p := by
      refine ⟨fun x y hxy ↦ Subtype.ext (frobenius_inj Q p (congrArg Subtype.val hxy)), ?_⟩
      rintro ⟨_, a, rfl⟩
      obtain ⟨b, hb⟩ := hs a
      refine ⟨⟨_, b, rfl⟩, Subtype.ext ?_⟩
      change (r b) ^ p = r a
      have hh := map_dvd r hb
      rw [map_sub, map_pow, map_natCast, hz, zero_dvd_iff, sub_eq_zero] at hh
      exact hh.symm
    have : Algebra.IsIntegral R Q := by
      constructor
      intro z
      obtain ⟨w, rfl⟩ := hf z
      apply RingHom.IsIntegralElem.of_comp (f := r.rangeRestrict) (g := R.subtype)
      exact RingHom.IsIntegralElem.map (Algebra.IsIntegral.isIntegral (R := S) w) f
    have := perfectRing_of_integral_seminormal R Q p h
    exact PerfectRing.bijective_frobenius.surjective

omit hp in
theorem pi_roots (h : ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p) (a : ℕ → T) :
    ∃ b : ℕ → T, (p : ℕ → T) ∣ a - b ^ p := by
  choose b hb using fun n ↦ h (a n)
  choose c hc using fun n ↦ hb n
  exact ⟨b, c, funext hc⟩

end ScottishTwenty.Tail
end
