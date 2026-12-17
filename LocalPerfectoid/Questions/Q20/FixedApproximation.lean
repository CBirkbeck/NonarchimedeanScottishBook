module

public import LocalPerfectoid.Questions.Q20.TwentyDescent

/-! # Descent of the one-equation approximation

The exponent is uniform in the equation. No division by the group order,
cancellation of p or hypothesis on zero divisors is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Collision
open Polynomial LocalPerfectoid.ScottishBook.InvariantRoots

variable {S : Type*} [CommRing S] {p : ℕ} [hp : Fact p.Prime]

/-- Iterate inside the radical of a *single* equation. -/
private theorem iterate_approx {k : ℕ}
    (ha : ∀ x z : S, ∃ h : S, (∃ d : ℕ, x ^ p + p * z ∣ h ^ d) ∧
        (p : S) ∣ (h - x) ^ (p ^ k))
    (hs : ∀ x : S, ∃ y, (p : S) ∣ x - y ^ p) (f : S) (n : ℕ) :
    ∃ y ∈ (Ideal.span {f}).radical,
      (p : S) ∣ y ^ (p ^ (k + n)) - f ^ (p ^ k) := by
  induction n with
  | zero => exact ⟨f, Ideal.le_radical (Ideal.mem_span_singleton_self _), by simp⟩
  | succ n ih =>
    obtain ⟨a, ha', he⟩ := ih
    obtain ⟨x, z, hz⟩ := hs a
    have hx : a = x ^ p + p * z := (sub_eq_iff_eq_add'.mp hz)
    obtain ⟨y, ⟨d, hd⟩, hy⟩ := ha x z
    rw [← hx] at hd
    refine ⟨y, ?_, ?_⟩
    · exact Ideal.radical_idem (I := Ideal.span {f}) ▸
        (show y ∈ (Ideal.span {f}).radical.radical from ⟨d,
          Ideal.mem_of_dvd _ hd ha'⟩)
    · have hxy := (hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all y x) k).mp hy
      have hya : (p : S) ∣ y ^ (p ^ (k + 1)) - a ^ (p ^ k) := by
        have h₁ := hxy.trans (sub_dvd_pow_sub_pow _ _ p)
        have h₂ := (show (p : S) ∣ a - x ^ p from ⟨z, hz⟩).trans
          (sub_dvd_pow_sub_pow _ _ (p ^ k))
        rw [← pow_mul, ← pow_mul] at h₁
        rw [← pow_mul, mul_comm p (p ^ k)] at h₂
        simpa only [pow_succ, sub_sub_sub_cancel_right] using dvd_sub h₁ h₂
      have h := hya.trans (sub_dvd_pow_sub_pow _ _ (p ^ n))
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        show k + 1 + n = k + n.succ by omega] at h
      simpa only [sub_add_sub_cancel] using dvd_add h he

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G S]

omit hp in
private theorem fixed_power_dvd (a b : FixedPoints.subring S G) (h : (a : S) ∣ (b : S)) :
    a ∣ b ^ Fintype.card G := by
  obtain ⟨z, hz⟩ := h
  have hf (g : G) : g • (∏ i : G, i • z) = ∏ i : G, i • z := by
    change MulSemiringAction.toRingHom G S g _ = _
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun i ↦ mul_smul g i z |>.symm
  apply (dvd_pow_self a (Fintype.card_pos (α := G)).ne').trans
  refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
  change (b : S) ^ Fintype.card G = (a : S) ^ Fintype.card G * ∏ i : G, i • z
  have he (i : G) : (b : S) = (a : S) * (i • z) := by
    calc
      _ = i • (b : S) := (b.property i).symm
      _ = _ := by rw [hz, smul_mul', show i • (a : S) = a from a.property i]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
    congrArg (fun f : G → S ↦ ∏ i, f i) (funext he)

omit hp in
private theorem orbit_coeff {T : Type*} [CommRing T] (φ : S →+* T) (y : S) (a : T)
    (h : ∀ g : G, φ (g • y) = a) (q : ℕ) (hq : q ≤ Fintype.card G) :
    φ ((MulSemiringAction.charpoly G (-y)).coeff (Fintype.card G - q)) =
      a ^ q * (Nat.choose (Fintype.card G) q : T) := by
  have hpoly : Polynomial.map φ (MulSemiringAction.charpoly G (-y)) =
      (X + C a) ^ Fintype.card G := by
    rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod]
    simp [smul_neg, h]
  rw [← coeff_map, hpoly, coeff_X_add_C_pow, Nat.sub_sub_self hq, Nat.choose_symm hq]

/-- Finite group descent of the algebraic input to the radical and
collision theorems. The action need not be free, even over p. -/
theorem AlgebraicApproximation.fixed (ha : AlgebraicApproximation p S)
    (hs : ∀ x : S, ∃ y, (p : S) ∣ x - y ^ p) :
    AlgebraicApproximation p (FixedPoints.subring S G) := by
  obtain ⟨k, hk⟩ := ha
  let N := Fintype.card G
  let m := multiplicity p N
  let q := p ^ m
  let r := k + (m + 1)
  have hN : 0 < N := Fintype.card_pos
  have hq : q ≤ N := Nat.le_of_dvd hN (pow_multiplicity_dvd p N)
  have hq' : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨u, v, hu⟩ := Nat.isCoprime_iff_coprime.mpr (choose_coprime p hN)
  refine ⟨r + N, fun x z ↦ ?_⟩
  let f := x ^ p + p * z
  obtain ⟨y, hy, he⟩ := iterate_approx hk hs (f : S) (m + 1)
  let c := (MulSemiringAction.charpoly G (-y)).coeff (N - q)
  let b : FixedPoints.subring S G := ⟨c * (u : S), fun g ↦ by
    change MulSemiringAction.toRingHom G S g (c * (u : S)) = _
    rw [map_mul, map_intCast]
    exact congrArg (· * (u : S)) (MulSemiringAction.smul_coeff_charpoly (-y) (N - q) g)⟩
  refine ⟨b, ?_, ?_⟩
  · let I := (Ideal.span {(f : S)}).radical
    let φ := Ideal.Quotient.mk I
    have hgy (g : G) : φ (g • y) = 0 := by
      obtain ⟨d, hd⟩ := hy
      have h := map_dvd (MulSemiringAction.toRingHom G S g) (Ideal.mem_span_singleton.mp hd)
      rw [map_pow, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
        show g • (f : S) = f from f.property g] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨d, Ideal.mem_span_singleton.mpr h⟩
    have hb : (b : S) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change φ (c * (u : S)) = 0
      rw [map_mul, show φ c = _ from orbit_coeff G φ y 0 hgy q hq, zero_pow hq', zero_mul, zero_mul]
    obtain ⟨d, hd⟩ := hb
    refine ⟨d * N, ?_⟩
    rw [pow_mul]
    exact fixed_power_dvd G f (b ^ d) (Ideal.mem_span_singleton.mp hd)
  · let J := Ideal.span {(p : S)}
    let φ := Ideal.Quotient.mk J
    have hpow : φ ((b : S) ^ (p ^ r)) = φ ((x : S) ^ (p ^ r)) := by
      rcases subsingleton_or_nontrivial (S ⧸ J) with h | h
      · exact Subsingleton.elim _ _
      have hp0 : (p : S ⧸ J) = 0 := by
        rw [← map_natCast φ]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have : CharP (S ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
      let ψ := (iterateFrobenius (S ⧸ J) p r).comp φ
      have hψ (a : S) : ψ a = φ (a ^ (p ^ r)) := by
        rw [RingHom.comp_apply, iterateFrobenius_def, map_pow]
      have hgy (g : G) : ψ (g • y) = φ ((f : S) ^ (p ^ k)) := by
        rw [hψ]
        apply Ideal.Quotient.eq.mpr
        apply Ideal.mem_span_singleton.mpr
        have h := map_dvd (MulSemiringAction.toRingHom G S g) he
        rw [map_natCast, map_sub, map_pow, map_pow, MulSemiringAction.toRingHom_apply,
          MulSemiringAction.toRingHom_apply, show g • (f : S) = f from f.property g] at h
        exact h
      have hinv : (N.choose q : S ⧸ J) * (u : S ⧸ J) = 1 := by
        have h' := congrArg (Int.castRingHom (S ⧸ J)) hu
        rw [mul_comm]
        simpa [map_add, map_mul, hp0] using h'
      have hf : φ (f : S) = φ (x : S) ^ p := by
        change φ ((x : S) ^ p + (p : S) * (z : S)) = _
        rw [map_add, map_pow, map_mul, map_natCast, hp0, zero_mul, add_zero]
      rw [← hψ]
      change ψ (c * (u : S)) = _
      rw [map_mul, map_intCast, show ψ c = _ from orbit_coeff G ψ y _ hgy q hq,
        mul_assoc, hinv, mul_one, map_pow, hf, map_pow, ← pow_mul, ← pow_mul]
      congr 1
      unfold r q
      rw [pow_add, pow_succ]
      ac_rfl
    have hd : (p : S) ∣ ((b : S) - (x : S)) ^ (p ^ r) :=
      (hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all _ _) r).mpr
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hpow))
    have hfix := fixed_power_dvd G (p : FixedPoints.subring S G) ((b - x) ^ (p ^ r)) (by
      rw [Subring.coe_natCast, Subring.coe_pow]
      exact hd)
    rw [pow_add, pow_mul]
    exact hfix.trans (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)

open TauCeti TauCeti.Huber TauCeti.Perfectoid

/-- Application to the actual integral lattice of a perfectoid ring. -/
theorem approximation_fixed_lattice {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] [MulSemiringAction G (powerBoundedSubring R)]
    (h : AlgebraicApproximation p (powerBoundedSubring R)) :
    AlgebraicApproximation p (FixedPoints.subring (powerBoundedSubring R) G) :=
  AlgebraicApproximation.fixed G h IsPerfectoidTateRing.exists_natCast_dvd_sub_pow

end ScottishTwenty.Collision
end
