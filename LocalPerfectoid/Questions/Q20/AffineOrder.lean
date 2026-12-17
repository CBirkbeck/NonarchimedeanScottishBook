module
public import LocalPerfectoid.Questions.Q20.AffineCyclic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Cyclotomic labels on geometric fibres of arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable.Radical
open Function Finset Polynomial

variable {m : ℕ} [NeZero m] {K : Type} [Field K]

/-- A characteristic divisor of the exponent changes the order of the
distinguished root and causes the same collapse in every radical fibre. -/
theorem effective (m : ℕ) [NeZero m] (K : Type) [Field K] :
    ∃ n : ℕ, n ∣ m ∧ (∀ z : K, (cyclotomic m K).IsRoot z ↔ IsPrimitiveRoot z n) ∧
      ∀ x y : K, x ^ m = y ^ m → x ^ n = y ^ n := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h
  · let p := ringChar K
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) p hp.ne_one
    have : NeZero (n : K) := ⟨fun h ↦ hn ((CharP.cast_eq_zero_iff K p n).mp h)⟩
    refine ⟨n, he ▸ dvd_mul_left _ _, fun z ↦ ?_, ?_⟩
    · rw [he]
      exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP
    · intro x y hxy
      apply iterateFrobenius_inj K p k
      rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul, mul_comm n, ← he, hxy]
  · have : CharP K 0 := h ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact ⟨m, dvd_refl _, fun z ↦ isRoot_cyclotomic_iff, fun _ _ h ↦ h⟩

theorem coprime_power {z : K} (hz : (cyclotomic m K).IsRoot z) (u : (ZMod m)ˣ) :
    (cyclotomic m K).IsRoot (z ^ u.val.val) := by
  obtain ⟨n, hn, he, _⟩ := effective m K
  exact (he _).mpr (((he _).mp hz).pow_of_coprime _ ((ZMod.val_coe_unit_coprime u).of_dvd_right hn))

theorem move_any {a b x y : K}
    (ha : (cyclotomic m K).IsRoot a) (hb : (cyclotomic m K).IsRoot b) (he : x ^ m = y ^ m) :
    ∃ g : Aff m, a ^ g.u.val.val = b ∧ a ^ g.v.val * x = y := by
  obtain ⟨n, hn, h, hxy⟩ := effective m K
  have : NeZero n := ⟨fun e ↦ NeZero.ne m (eq_zero_of_zero_dvd (e ▸ hn))⟩
  have ha' := (h _).mp ha
  obtain ⟨l, hl, hl'⟩ := move ha' ((h _).mp hb) (hxy x y he)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hn l.u
  refine ⟨⟨u, l.v.val⟩, ?_, ?_⟩
  · have hh := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val] at hh
    change a ^ u.val.val = b
    rw [← aexp_nat a ha'.pow_eq_one, hh]; exact hl
  · change a ^ ((l.v.val : ZMod m).val) * x = y
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (l.v.val_lt.trans_le
      (Nat.le_of_dvd (NeZero.pos m) hn))]
    exact hl'

end ScottishTwenty.Solvable.Radical
end
