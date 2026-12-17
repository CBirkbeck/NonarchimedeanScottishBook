module
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-! # Localization of the square and cube criterion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti

theorem aic_local (A : Type) [CommRing A] [IsAbsolutelyIntegrallyClosed A]
    (p : Ideal A) [p.IsPrime] : IsAbsolutelyIntegrallyClosed (Localization.AtPrime p) :=
  IsAbsolutelyIntegrallyClosed.of_isLocalization p.primeCompl

theorem swan_localization {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (hs : SwanSeminormal A) : SwanSeminormal B := by
  intro a b he
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj M a
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj M b
  let j := algebraMap A B
  change a * j s = j x at hx
  change b * j t = j y at hy
  let u : A := s.val * t.val
  let X := x * t.val * u
  let Y := y * s.val * u ^ 2
  have hX : j X = a * (j u) ^ 2 := by
    unfold X
    rw [map_mul, map_mul, ← hx]
    unfold u
    rw [map_mul]
    ring
  have hY : j Y = b * (j u) ^ 3 := by
    unfold Y
    rw [map_mul, map_mul, ← hy, map_pow]
    unfold u
    rw [map_mul]
    ring
  have hh : j (X ^ 3) = j (Y ^ 2) := by
    rw [map_pow, map_pow, hX, hY, mul_pow, mul_pow, he]
    ring
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := M) hh
  have h : ((c : A) ^ 2 * X) ^ 3 = ((c : A) ^ 3 * Y) ^ 2 := by
    rw [mul_pow _ X, mul_pow _ Y, ← pow_mul (c : A), ← pow_mul (c : A)]
    exact (show (c : A) ^ 6 * X ^ 3 = (c : A) ^ 6 * Y ^ 2 by
      rw [pow_succ (c : A) 5, mul_assoc _ _ (X ^ 3), mul_assoc _ _ (Y ^ 2), hc])
  obtain ⟨z, hz, hz'⟩ := hs _ _ h
  have hv : IsUnit (j c * j u) := (IsLocalization.map_units B c).mul
    (IsLocalization.map_units B (s * t))
  obtain ⟨v, hv'⟩ := hv.exists_right_inv
  refine ⟨j z * v, ?_, ?_⟩
  · rw [mul_pow, ← map_pow j, hz, map_mul, map_pow, hX]
    calc
      _ = a * (j c * j u * v) ^ 2 := by ring
      _ = a := by rw [hv', one_pow, mul_one]
  · rw [mul_pow, ← map_pow j, hz', map_mul, map_pow, hY]
    calc
      _ = b * (j c * j u * v) ^ 3 := by ring
      _ = b := by rw [hv', one_pow, mul_one]

end ScottishTwenty.Ordinary
end
