module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.Coprime.Lemmas
public import TauCeti.Algebra.Ring.SubOnePow
public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# An invariant approximation to a p-th root

Write the order of the group as N = p^k m with p not dividing m. The
coefficient of degree N - p^k in the orbit polynomial of -y is invariant.
When all conjugates of y agree modulo t, this coefficient is congruent to
binom(N,p^k) y^(p^k). Lucas's theorem makes its scalar factor invertible
modulo t if t divides p. This avoids dividing by the group order.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.InvariantRoots
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

noncomputable section
set_option maxHeartbeats 900000

variable (p : ℕ) [hp : Fact p.Prime]

theorem choose_coprime {N : ℕ} (hN : 0 < N) :
    (N.choose (p ^ multiplicity p N)).Coprime p := by
  have hf : FiniteMultiplicity p N := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, hN⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd p N
  have h : N.choose (p ^ multiplicity p N) ≡ m [MOD p] := by
    simpa only [← hm, mul_one, Nat.choose_one_right] using
      (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := multiplicity p N)
        (a := m) (b := 1))
  refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hdm : p ∣ m := (h.dvd_iff dvd_rfl).mp hd
  have hbad : p ^ (multiplicity p N + 1) ∣ N := by
    rw [pow_succ]
    have hmul := Nat.mul_dvd_mul_left (p ^ multiplicity p N) hdm
    rwa [← hm] at hmul
  exact Nat.not_succ_le_self _ (hf.pow_dvd_iff_le_multiplicity.mp hbad)

variable {R : Type*} [CommRing R] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G R]

theorem invariant_approximation (t y : R) (ht : t ∣ (p : R))
    (hy : ∀ g : G, t ∣ g • y - y) :
    ∃ z : R, (∀ g : G, g • z = z) ∧ t ∣ y ^ (p ^ multiplicity p (Fintype.card G)) - z := by
  let N := Fintype.card G
  let q := p ^ multiplicity p N
  have hN : 0 < N := Fintype.card_pos
  have hq : q ≤ N := Nat.le_of_dvd hN (pow_multiplicity_dvd p N)
  obtain ⟨u, v, hu⟩ := Nat.isCoprime_iff_coprime.mpr (choose_coprime p hN)
  let c := (MulSemiringAction.charpoly G (-y)).coeff (N - q)
  refine ⟨c * (u : R), fun g => ?_, ?_⟩
  · change MulSemiringAction.toRingHom G R g (c * (u : R)) = _
    rw [map_mul, map_intCast]
    exact congrArg (· * (u : R)) (MulSemiringAction.smul_coeff_charpoly (-y) (N - q) g)
  let I : Ideal R := Ideal.span {t}
  let f := Ideal.Quotient.mk I
  have hp0 : (p : R ⧸ I) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ht)
  have hinv : (N.choose q : R ⧸ I) * (u : R ⧸ I) = 1 := by
    have h := congrArg (Int.castRingHom (R ⧸ I)) hu
    rw [mul_comm]
    simpa [map_add, map_mul, hp0] using h
  have hf (g : G) : f (g • y) = f y :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hy g))
  have hc : f c = f y ^ q * (N.choose q : R ⧸ I) := by
    have hpoly : Polynomial.map f (MulSemiringAction.charpoly G (-y)) =
        (X + C (f y)) ^ N := by
      rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod]
      simp [smul_neg, hf, N]
    unfold c
    rw [← coeff_map, hpoly, coeff_X_add_C_pow, Nat.sub_sub_self hq, Nat.choose_symm hq]
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
  change f (y ^ q) = f (c * (u : R))
  rw [map_pow, map_mul, map_intCast, hc, mul_assoc, hinv, mul_one]

omit hp in
theorem roots_mod_p (hs : ∀ x : R, ∃ y, (p : R) ∣ x - y ^ p)
    (x : R) (n : ℕ) : ∃ y, (p : R) ∣ x - y ^ (p ^ n) := by
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := hs z
    refine ⟨y, ?_⟩
    rw [pow_succ', pow_mul]
    simpa only [sub_add_sub_cancel] using
      dvd_add hz (hy.trans (sub_dvd_pow_sub_pow z (y ^ p) (p ^ n)))

theorem invariant_root (t : R) (ht : t ^ (p ^ (multiplicity p (Fintype.card G) + 1)) ∣ (p : R))
    (hc : ∀ (a : R) {n : ℕ}, n ≠ 0 → t ^ n ∣ a ^ n → t ∣ a)
    (hs : ∀ x : R, ∃ y, (p : R) ∣ x - y ^ p) (x : R) (hx : ∀ g : G, g • x = x) :
    ∃ z : R, (∀ g : G, g • z = z) ∧ t ∣ x - z ^ p := by
  let k := multiplicity p (Fintype.card G)
  let n := p ^ (k + 1)
  have hn : n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have htp := (dvd_pow_self t hn).trans ht
  obtain ⟨y, hy⟩ := roots_mod_p p hs x (k + 1)
  have hgy (g : G) : t ∣ g • y - y := by
    refine hc _ hn (ht.trans ((hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow
      (Commute.all _ _) (k + 1)).mpr ?_))
    have hg := map_dvd (MulSemiringAction.toRingHom G R g) hy
    rw [map_natCast, map_sub, map_pow, MulSemiringAction.toRingHom_apply,
      MulSemiringAction.toRingHom_apply, hx] at hg
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hy hg
  obtain ⟨z,hz,hz'⟩ := invariant_approximation p G t y htp hgy
  refine ⟨z,hz,?_⟩
  rw [pow_succ, pow_mul] at hy
  simpa only [k, sub_add_sub_cancel] using
    dvd_add (htp.trans hy) (hz'.trans (sub_dvd_pow_sub_pow _ z p))

end
end LocalPerfectoid.ScottishBook.InvariantRoots
