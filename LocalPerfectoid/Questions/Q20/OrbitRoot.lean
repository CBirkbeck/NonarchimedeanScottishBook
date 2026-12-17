module
public import LocalPerfectoid.Questions.Q20.FixedApproximation

/-! # Lifting invariant roots modulo the radical of p

The order of the group need not be a unit. A sufficiently deep Frobenius
root has invariant reduction by uniqueness. An orbit coefficient then
lifts the desired shallower root as an actual invariant.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open Polynomial LocalPerfectoid.ScottishBook.InvariantRoots

/-- Global invariant representatives of pth roots modulo the radical of p.
No restriction on p-torsion in the ring or the group is needed. -/
theorem orbit_root (G : Type) [Group G] [Fintype G] {R : Type} [CommRing R]
    [MulSemiringAction G R] (p : ℕ) [hp : Fact p.Prime]
    (h : ∀ x : R, ∃ y : R, x - y ^ p ∈ (Ideal.span {(p : R)}).radical)
    (x : R) (hx : ∀ g : G, g • x = x) :
    ∃ y : R, (∀ g : G, g • y = y) ∧ x - y ^ p ∈ (Ideal.span {(p : R)}).radical := by
  let I := (Ideal.span {(p : R)}).radical
  let φ := Ideal.Quotient.mk I
  rcases subsingleton_or_nontrivial (R ⧸ I) with h₀ | h₀
  · exact ⟨0, fun _ ↦ smul_zero _, Ideal.Quotient.eq.mp (Subsingleton.elim _ _)⟩
  have hp0 : (p : R ⧸ I) = 0 := by
    rw [← map_natCast φ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  have : IsReduced (R ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical _)
  let N := Fintype.card G
  let m := multiplicity p N
  let q := p ^ m
  have hN : 0 < N := Fintype.card_pos
  have hq : q ≤ N := Nat.le_of_dvd hN (pow_multiplicity_dvd p N)
  obtain ⟨u, v, hu⟩ := Nat.isCoprime_iff_coprime.mpr (choose_coprime p hN)
  have hdeep (n : ℕ) : ∃ y : R, φ x = φ (y ^ (p ^ n)) := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := h a
      have hab : φ a = φ (b ^ p) := Ideal.Quotient.eq.mpr hb
      exact ⟨b, by rw [ha, pow_succ', pow_mul, map_pow φ a, hab, map_pow φ (b ^ p)]⟩
  obtain ⟨y, hy⟩ := hdeep (m + 1)
  have hgy (g : G) : φ (g • y) = φ y := by
    apply iterateFrobenius_inj _ p (m + 1)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hy]
    obtain ⟨d, hd⟩ := Ideal.Quotient.eq.mp hy.symm
    have e := map_dvd (MulSemiringAction.toRingHom G R g) (Ideal.mem_span_singleton.mp hd)
    rw [map_natCast, map_pow, map_sub, map_pow, MulSemiringAction.toRingHom_apply,
      MulSemiringAction.toRingHom_apply, hx] at e
    exact Ideal.Quotient.eq.mpr ⟨d, Ideal.mem_span_singleton.mpr e⟩
  let c := (MulSemiringAction.charpoly G (-y)).coeff (N - q)
  refine ⟨c * (u : R), fun g ↦ ?_, Ideal.Quotient.eq.mp ?_⟩
  · change MulSemiringAction.toRingHom G R g (c * (u : R)) = _
    rw [map_mul, map_intCast]
    exact congrArg (· * (u : R)) (MulSemiringAction.smul_coeff_charpoly (-y) (N - q) g)
  have hpoly : Polynomial.map φ (MulSemiringAction.charpoly G (-y)) =
      (X + C (φ y)) ^ N := by
    rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod]
    simp [smul_neg, hgy, N]
  have hc : φ c = (φ y) ^ q * (N.choose q : R ⧸ I) := by
    unfold c
    rw [← coeff_map, hpoly, coeff_X_add_C_pow, Nat.sub_sub_self hq, Nat.choose_symm hq]
  have hinv : (N.choose q : R ⧸ I) * (u : R ⧸ I) = 1 := by
    have h' := congrArg (Int.castRingHom (R ⧸ I)) hu
    rw [mul_comm]
    simpa [map_add, map_mul, hp0] using h'
  change φ x = φ ((c * (u : R)) ^ p)
  rw [hy, map_pow, map_pow φ (c * (u : R)), map_mul, map_intCast, hc, mul_assoc, hinv,
    mul_one, ← pow_mul, pow_succ]

end ScottishTwenty.Ordinary
end
