module

public import LocalPerfectoid.Questions.Q20.Kummer
public import TauCeti.RingTheory.Perfectoid.Integral.IteratedFrobenius
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-! # Lifting the radical of p from a quotient

Evaluation modulo p detects divisibility by any divisor of p. Thus one can
descend divisibility from the completion even if the original quotient has
p-torsion or is not separated.
-/

@[expose] public section
namespace ScottishTwenty.IntegralGlue

open TauCeti TauCeti.Perfectoid

/-- Reflect divisibility by a divisor of the parameter via the first
coordinate of the adic completion. -/
theorem dvd_of_completion {T : Type*} [CommRing T] {a v x : T} (hv : v ∣ a)
    (h : algebraMap T (AdicCompletion (Ideal.span {a}) T) v ∣
      algebraMap T (AdicCompletion (Ideal.span {a}) T) x) : v ∣ x := by
  let I := Ideal.span {a}
  obtain ⟨z, hz⟩ := h
  let e := AdicCompletion.evalₐ I 1
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e z)
  have he := congrArg e hz
  unfold e at he hy
  rw [map_mul, ← hy, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, ← map_mul, Ideal.Quotient.eq] at he
  rw [pow_one, Ideal.mem_span_singleton] at he
  change a ∣ x - v * y at he
  simpa only [sub_add_cancel] using dvd_add (hv.trans he) (dvd_mul_right v y)

/-- A p-power root of p up to a unit in an arbitrary algebra over an
integral perfectoid ring, including the zero ring. -/
theorem root_parameter (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsIntegralPerfectoid p R] (S : Type*) [CommRing S] [Algebra R S] (n : ℕ) :
    ∃ v : S, Associated (v ^ p ^ n) (p : S) := by
  obtain ⟨D⟩ := Kummer.data_of_integral p R
  have hh : D.t n ^ p ^ n = D.t 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' p n, pow_mul, D.roots, ih]
  have ha : Associated (D.t n ^ p ^ n) (p : R) :=
    ⟨D.e, by rw [hh, mul_comm, ← D.base]⟩
  refine ⟨algebraMap R S (D.t n), ?_⟩
  simpa only [map_pow, map_natCast] using ha.map (algebraMap R S)

/-- A fixed power bound on the original element gives the same bound
on its lift, provided that bound is a power of p. -/
theorem lift_pow (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsIntegralPerfectoid p R] {S : Type*} [CommRing S] [Algebra R S] (J : Ideal S)
    (h : IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : S ⧸ J)}) (S ⧸ J)))
    (n : ℕ) (x : S ⧸ J) (hx : (p : S ⧸ J) ∣ x ^ p ^ n) :
    ∃ y : S, (p : S) ∣ y ^ p ^ n ∧ Ideal.Quotient.mk J y = x := by
  obtain ⟨v, hv⟩ := root_parameter p R S n
  let q := Ideal.Quotient.mk J
  let C := AdicCompletion (Ideal.span {(p : S ⧸ J)}) (S ⧸ J)
  let i := algebraMap (S ⧸ J) C
  have ha : Associated (i (q v) ^ p ^ n) (p : C) := by
    simpa only [map_pow, map_natCast, RingHom.comp_apply] using hv.map (i.comp q)
  have he : Ideal.span {i (q v) ^ p ^ n} = Ideal.span {(p : C)} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · exact ha.symm.dvd
    · exact ha.dvd
  have hd : i (q v) ∣ i x :=
    (IsIntegralPerfectoid.dvd_iff_natCast_dvd_pow_pow he).mpr
      (by simpa only [map_natCast, map_pow] using map_dvd i hx)
  have hq : q v ∣ (p : S ⧸ J) := by
    have := (dvd_pow_self v (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).trans hv.dvd
    simpa only [map_natCast] using map_dvd q this
  obtain ⟨z, hz⟩ := dvd_of_completion hq hd
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨v * a, ?_, ?_⟩
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hv.symm.dvd _
  · rw [map_mul, ha, hz]

/-- The quotient can be arbitrary. There is no integrality hypothesis
on S over the perfectoid base. -/
theorem lift_radical (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R]
    [IsIntegralPerfectoid p R] {S : Type*} [CommRing S] [Algebra R S] (J : Ideal S)
    (h : IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : S ⧸ J)}) (S ⧸ J))) :
    ∀ x : S ⧸ J, x ∈ (Ideal.span {(p : S ⧸ J)}).radical →
      ∃ y : S, y ∈ (Ideal.span {(p : S)}).radical ∧ Ideal.Quotient.mk J y = x := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hd := (Ideal.mem_span_singleton.mp hn).trans
    (pow_dvd_pow x (Nat.lt_pow_self hp.out.one_lt).le)
  obtain ⟨y, hy, he⟩ := lift_pow p R J h n x hd
  exact ⟨y, ⟨p ^ n, Ideal.mem_span_singleton.mpr hy⟩, he⟩

end ScottishTwenty.IntegralGlue
