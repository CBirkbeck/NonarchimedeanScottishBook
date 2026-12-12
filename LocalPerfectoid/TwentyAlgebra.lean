module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Seminormal algebras over a perfect ring in characteristic p

Fix x and consider the ideal of coefficients a for which a^p x is a
p-th power. At a minimal prime of this ideal, perfection of the residue
field gives a relation y = s^p x - v^p in the prime, with s outside.
Minimality gives a power of y in the ideal after clearing a denominator t.
Then (t^p y)^(np+1) is a p-th power. All sufficiently large powers of
t^p y are p-th powers, so the square-cube condition descends to the first
power. Hence ts is in the ideal, a contradiction.
-/

@[expose] public section
namespace ScottishTwenty

/-- Swan's square-cube condition for seminormality. Reducedness is imposed separately. -/
def SwanSeminormal (B : Type) [CommRing B] : Prop :=
  ∀ x y : B, x ^ 3 = y ^ 2 → ∃ z : B, z ^ 2 = x ∧ z ^ 3 = y

variable {A B : Type} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime]

private theorem res_charP [CharP B p] (q : Ideal B) [q.IsPrime] :
    CharP q.ResidueField p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (algebraMap B q.ResidueField), CharP.cast_eq_zero B p, map_zero]

private theorem residue_surj (q : Ideal B) [q.IsPrime] (x : q.ResidueField) :
    ∃ a b : B, b ∉ q ∧ algebraMap B q.ResidueField a / algebraMap B q.ResidueField b = x := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (B ⧸ q) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, fun h => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr h), hx⟩

/-- Every residue field of a perfect ring is perfect. -/
theorem residue_perfect [CharP A p] [PerfectRing A p] (q : Ideal A) [q.IsPrime] :
    PerfectField q.ResidueField := by
  have := res_charP p q
  suffices PerfectRing q.ResidueField p from PerfectRing.toPerfectField _ p
  apply PerfectRing.ofSurjective
  intro x
  obtain ⟨a, b, -, rfl⟩ := residue_surj q x
  obtain ⟨u, rfl⟩ := surjective_frobenius A p a
  obtain ⟨v, rfl⟩ := surjective_frobenius A p b
  exact ⟨algebraMap A q.ResidueField u / algebraMap A q.ResidueField v,
    by simp [frobenius_def]⟩

/-- Perfection of all residue fields persists under integral extensions. -/
theorem integral_residue_perfect (A : Type) [CommRing A] [Algebra A B] [Algebra.IsIntegral A B]
    [CharP A p] [PerfectRing A p] (q : Ideal B) [q.IsPrime] : PerfectField q.ResidueField := by
  let r := q.under A
  have : q.LiesOver r := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver r q
  have := residue_perfect p r
  exact Algebra.IsAlgebraic.perfectField r.ResidueField

private theorem integral_residue_root (q : Ideal B) [q.IsPrime] [PerfectField q.ResidueField]
    [CharP B p] (x : B) : ∃ s v : B, s ∉ q ∧ s ^ p * x - v ^ p ∈ q := by
  have := res_charP p q
  have := PerfectField.toPerfectRing (K := q.ResidueField) p
  obtain ⟨z, hz⟩ := surjective_frobenius q.ResidueField p (algebraMap B q.ResidueField x)
  obtain ⟨a, b, hb, rfl⟩ := residue_surj q z
  refine ⟨b, a, hb, Ideal.algebraMap_residueField_eq_zero.mp ?_⟩
  simp only [map_sub, map_mul, map_pow, ← hz, frobenius_def, div_pow]
  have hb' : algebraMap B q.ResidueField b ≠ 0 := Ideal.algebraMap_residueField_eq_zero.not.mpr hb
  rw [mul_div_cancel₀ _ (pow_ne_zero p hb'), sub_self]

variable [CharP B p] [IsReduced B]

private theorem square_cube_power (hs : SwanSeminormal B) (x : B)
    (h2 : ∃ a : B, a ^ p = x ^ 2) (h3 : ∃ b : B, b ^ p = x ^ 3) :
    ∃ z : B, z ^ p = x := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have hab : a ^ 3 = b ^ 2 := by
    apply frobenius_inj B p
    rw [map_pow, map_pow]
    change (a ^ p) ^ 3 = (b ^ p) ^ 2
    rw [ha, hb, ← pow_mul, ← pow_mul]
  obtain ⟨z, hz, hz'⟩ := hs a b hab
  refine ⟨z, sub_eq_zero.mp <| IsReduced.eq_zero _ ⟨3, ?_⟩⟩
  have he2 : (z ^ p) ^ 2 = x ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hz, ha]
  have he3 : (z ^ p) ^ 3 = x ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, hz', hb]
  calc
    _ = 4 * ((z ^ p) ^ 3 - x ^ 3) - 3 * (z ^ p + x) * ((z ^ p) ^ 2 - x ^ 2) := by ring
    _ = 0 := by rw [he2, he3]; ring

private theorem cofinite_power (hs : SwanSeminormal B) (x : B) (n : ℕ)
    (h : ∀ m ≥ n, ∃ z : B, z ^ p = x ^ m) : ∃ z : B, z ^ p = x := by
  induction n with
  | zero => simpa using h 1 (by omega)
  | succ n ih =>
    apply ih
    intro m hm
    by_cases hn : m = 0
    · exact ⟨1, by simp [hn]⟩
    apply square_cube_power p hs
    · rw [← pow_mul]
      exact h _ (by omega)
    · rw [← pow_mul]
      exact h _ (by omega)

private theorem power_of_power_succ (hs : SwanSeminormal B) (x z : B) (N : ℕ)
    (h : z ^ p = x ^ (N * p + 1)) : ∃ y : B, y ^ p = x := by
  have hp := (Fact.out : p.Prime).pos
  apply cofinite_power p hs x (N*p*p)
  intro m hm
  have hr : N * (m % p) ≤ m / p :=
    (Nat.mul_le_mul_left N (Nat.mod_lt m hp).le).trans ((Nat.le_div_iff_mul_le hp).mpr hm)
  let j := m / p - N * (m % p)
  have he : j * p + (N * p + 1) * (m % p) = m := by
    calc
      _ = m % p + p * (j + N * (m % p)) := by ring
      _ = m := by rw [show j + N * (m % p) = m / p from Nat.sub_add_cancel hr, Nat.mod_add_div]
  refine ⟨x ^ j * z ^ (m % p), ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m % p), pow_mul z, h, ← pow_mul, ← pow_add, he]

/-- Coefficients whose p-th powers move x into the image of Frobenius. -/
private def obstruction (x : B) : Ideal B where
  carrier := {a : B | ∃ b : B, b ^ p = a ^ p * x}
  zero_mem' := ⟨0, by simp [(Fact.out : p.Prime).ne_zero]⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [add_pow_char, add_pow_char, hu, hv, add_mul]⟩
  smul_mem' := by
    rintro a b ⟨u, hu⟩
    exact ⟨a*u, by rw [smul_eq_mul, mul_pow, mul_pow, hu, mul_assoc]⟩

private theorem obstruction_trivial (hs : SwanSeminormal B)
    (hr : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField) (x : B) :
    obstruction p x = ⊤ := by
  by_contra h
  obtain ⟨⟨q,hq⟩⟩ := Ideal.nonempty_minimalPrimes h
  have hqp : q.IsPrime := hq.1.1
  have := hr q
  obtain ⟨s, v, hs', hv⟩ := integral_residue_root p q x
  let y := s ^ p * x - v ^ p
  let L := Localization.AtPrime q
  have hy : algebraMap B L y ∈ ((obstruction p x).map (algebraMap B L)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L q _ hq]
    exact Ideal.mem_map_of_mem _ hv
  obtain ⟨n, hn⟩ := hy
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl L] at hn
  obtain ⟨t, ht, z, hz⟩ := hn

  have hw : (s*z - t*y^n*v)^p = t^p * y^(n*p+1) := by
    rw [sub_pow_char, mul_pow, mul_pow, hz, mul_pow t, pow_succ, pow_mul y]
    dsimp [y]
    ring
  have hw' : (t^(n*p) * (s*z - t*y^n*v))^p = (t^p * y)^(n*p+1) := by
    rw [mul_pow, hw, mul_pow (t^p), pow_succ (t^p), ← pow_mul t, mul_comm (n*p) p, pow_mul]
    ring
  obtain ⟨u, hu⟩ := power_of_power_succ p hs _ _ n hw'
  have htq : t * s ∈ obstruction p x := by
    refine ⟨u + t*v, ?_⟩
    rw [add_pow_char, mul_pow, mul_pow, hu]
    dsimp [y]
    ring
  exact (hqp.mem_or_mem (hq.1.2 htq)).elim ht hs'

/-- A reduced seminormal ring in characteristic p with perfect residue fields at
all primes is perfect. No Noetherian hypothesis is required. -/
theorem perfectRing_of_residue_perfect (hs : SwanSeminormal B)
    (hr : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField) : PerfectRing B p := by
  apply PerfectRing.ofSurjective
  intro x
  have h := (Ideal.eq_top_iff_one _).mp (obstruction_trivial p hs hr x)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by simpa [frobenius_def] using hz⟩

/-- Applies to a Swan seminormalization of any module-finite algebra over a
perfect base, since the composite extension is integral. -/
theorem perfectRing_of_integral_seminormal (A B : Type) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (p : ℕ) [Fact p.Prime]
    [CharP A p] [CharP B p] [PerfectRing A p] [IsReduced B] (hs : SwanSeminormal B) :
    PerfectRing B p :=
  perfectRing_of_residue_perfect p hs (fun q _ => integral_residue_perfect p A q)

/-- Integral closure in a perfect ring is closed under all p-th roots. -/
theorem perfect_integralClosure (R B : Type) [CommRing R] [CommRing B]
    [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP B p] [PerfectRing B p] :
    PerfectRing (integralClosure R B) p := by
  have h := PerfectRing.bijective_frobenius (R := B) (p := p)
  refine ⟨?_, ?_⟩
  · exact fun x y he => Subtype.ext (h.1 (congrArg Subtype.val he))
  · intro x
    obtain ⟨y, hy⟩ := h.2 x.val
    change y ^ p = x.val at hy
    have hxy : IsIntegral R (y^p) := by rw [hy]; exact x.property
    exact ⟨⟨y, IsIntegral.of_pow (Fact.out : p.Prime).pos hxy⟩, Subtype.ext hy⟩

end ScottishTwenty
