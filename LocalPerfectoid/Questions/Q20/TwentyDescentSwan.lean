module

public import LocalPerfectoid.Questions.Q20.TwentyMain
import Mathlib.Tactic.Ring

/-!
# Algebraic descent to a Swan-seminormal base

Suppose every element of a finite, reduced, faithful algebra is a scalar
on each reduced fibre. Then every element comes from the base, provided
the base is Swan-seminormal. The conductor and a minimal prime argument
work without noetherian assumptions.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

/-- The element has a single rational value on the reduced fibre over q. -/
def ScalarFibre (q : Ideal B) (x : R) : Prop :=
  ∃ s a : B, s ∉ q ∧ algebraMap B R s * x - algebraMap B R a ∈
      (q.map (algebraMap B R)).radical

private def conductor (B R : Type) [CommRing B] [CommRing R] [Algebra B R] : Ideal R where
  carrier := {x | ∀ y : R, x * y ∈ (algebraMap B R).range}
  zero_mem' y := by simp
  add_mem' {x y} hx hy z := by
    rw [add_mul]
    exact (algebraMap B R).range.add_mem (hx z) (hy z)
  smul_mem' a x hx y := by
    rw [smul_eq_mul, mul_comm a x, mul_assoc]
    exact hx _

variable (hinj : Function.Injective (algebraMap B R)) (hs : SwanSeminormal B)
    [IsReduced R]

include hinj hs in
private theorem range_of_large_powers (x : R) (n : ℕ)
    (h : ∀ m ≥ n, x ^ m ∈ (algebraMap B R).range) : x ∈ (algebraMap B R).range := by
  induction n with
  | zero => simpa using h 1 (by decide)
  | succ n ih =>
    apply ih
    intro m hm
    by_cases he : m = 0
    · simp [he]
    obtain ⟨a, ha⟩ := h (m * 2) (by omega)
    obtain ⟨b, hb⟩ := h (m * 3) (by omega)
    rw [pow_mul] at ha hb
    have hab : a ^ 3 = b ^ 2 := by
      apply hinj
      rw [map_pow, map_pow, ha, hb, ← pow_mul (x ^ m), ← pow_mul (x ^ m)]
    obtain ⟨z, hz, hz'⟩ := hs _ _ hab
    refine ⟨z, sub_eq_zero.mp (IsReduced.eq_zero _ ⟨3, ?_⟩)⟩
    rw [← hz, map_pow] at ha
    rw [← hz', map_pow] at hb
    let u := algebraMap B R z
    change (u - x ^ m) ^ 3 = 0
    change u ^ 2 = (x ^ m) ^ 2 at ha
    change u ^ 3 = (x ^ m) ^ 3 at hb
    calc
      _ = 4 * (u ^ 3 - (x ^ m) ^ 3) - 3 * (u + x ^ m) * (u ^ 2 - (x ^ m) ^ 2) := by ring
      _ = 0 := by rw [ha, hb]; ring

omit [IsReduced R] in
private theorem clear_minimal (D : Ideal R) (q : Ideal B) [q.IsPrime]
    (hq : q ∈ (D.comap (algebraMap B R)).minimalPrimes)
    {z : R} (hz : z ∈ (q.map (algebraMap B R)).radical) :
    ∃ t : B, t ∉ q ∧ ∃ n : ℕ, algebraMap B R t * z ^ n ∈ D := by
  let i := algebraMap B R
  let M := q.primeCompl.map i
  let L := Localization M
  let j := algebraMap R L
  have hl : q.map i ≤ ((D.map j).radical).comap j := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    let K := Localization.AtPrime q
    have h : algebraMap B K b ∈ ((D.comap i).map (algebraMap B K)).radical := by
      rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes K q _ hq]
      exact Ideal.mem_map_of_mem _ hb
    obtain ⟨n, hn⟩ := h
    rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl K] at hn
    obtain ⟨t, ht, hbt⟩ := hn
    change j (i b) ∈ (D.map j).radical
    refine ⟨n, ?_⟩
    rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff M L]
    refine ⟨i t, Submonoid.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    simpa only [Ideal.mem_comap, map_mul, map_pow] using hbt
  have h : j z ∈ (D.map j).radical :=
    ((Ideal.IsRadical.comap j (Ideal.radical_isRadical _)).radical_le_iff.mpr hl) hz
  obtain ⟨n, hn⟩ := h
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff M L] at hn
  obtain ⟨a, ha, han⟩ := hn
  obtain ⟨t, ht, rfl⟩ := Submonoid.mem_map.mp ha
  exact ⟨t, ht, n, han⟩

include hinj hs in
private theorem clear_fibre (q : Ideal B) [q.IsPrime]
    (hq : q ∈ ((conductor B R).comap (algebraMap B R)).minimalPrimes)
    (x : R) (hx : ScalarFibre q x) :
    ∃ d : B, d ∉ q ∧ algebraMap B R d * x ∈ (algebraMap B R).range := by
  let i := algebraMap B R
  obtain ⟨s, a, hs', ha⟩ := hx
  let z := i s * x - i a
  obtain ⟨t, ht, n, hn⟩ := clear_minimal (conductor B R) q hq ha
  have h : i t * z ∈ i.range := by
    apply range_of_large_powers hinj hs _ (n + 1)
    intro m hm
    obtain ⟨r, hr⟩ := dvd_pow_self (i t) (show m ≠ 0 by omega)
    obtain ⟨b, hb⟩ := pow_dvd_pow z (show n ≤ m by omega)
    rw [mul_pow, hr, hb, mul_mul_mul_comm]
    exact hn _
  have hd : t * s ∉ q := fun e ↦ (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› e).elim ht hs'
  refine ⟨t * s, hd, ?_⟩
  change i (t * s) * x ∈ i.range
  rw [map_mul, mul_assoc]
  simpa only [z, mul_sub, sub_add_cancel] using
    i.range.add_mem h (i.range.mul_mem (show i t ∈ i.range from ⟨t, rfl⟩) ⟨a, rfl⟩)

include hinj hs in
/-- A finite reduced subintegral extension of a Swan-seminormal algebra is
trivial. Rationality is tested simultaneously on the entire reduced fibre. -/
theorem finite_descent [Module.Finite B R]
    (hf : ∀ (q : Ideal B) [q.IsPrime] (x : R), ScalarFibre q x) :
    Function.Surjective (algebraMap B R) := by
  classical
  let i := algebraMap B R
  let I := (conductor B R).comap i
  suffices h : I = ⊤ by
    have ht : i 1 ∈ conductor B R := (Ideal.eq_top_iff_one _).mp h
    intro x
    have hx : i 1 * x ∈ i.range := ht x
    change x ∈ i.range
    simpa only [map_one, one_mul] using hx
  by_contra h
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_minimalPrimes h
  have hqp : q.IsPrime := hq.1.1
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := R)
  choose d hd hd' using fun x : R ↦ clear_fibre hinj hs q hq x (hf q x)
  let a := ∏ x ∈ S, d x
  have ha : a ∉ q := by
    intro e
    obtain ⟨x, _, hx⟩ := Ideal.IsPrime.prod_mem_iff.mp e
    exact hd _ hx
  apply ha
  apply hq.1.2
  change ∀ x : R, i a * x ∈ i.range
  intro x
  have hx : x ∈ Submodule.span B (S : Set R) := hS.symm ▸ (Submodule.mem_top : x ∈ ⊤)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    unfold a
    rw [← S.prod_erase_mul d hx, map_mul, mul_assoc]
    exact i.range.mul_mem ⟨_, rfl⟩ (hd' x)
  | zero => simp
  | add x y _ _ ih jh => rw [mul_add]; exact i.range.add_mem ih jh
  | smul b x _ ih =>
    rw [Algebra.smul_def, mul_left_comm]
    exact i.range.mul_mem ⟨b, rfl⟩ ih

end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

private theorem ScalarFibre.adjoin {q : Ideal B} [hq : q.IsPrime] {x : R}
    (hx : ScalarFibre q x) {y : R} (hy : y ∈ Algebra.adjoin B {x}) : ScalarFibre q y := by
  let i := algebraMap B R
  let I := (q.map i).radical
  induction hy using Algebra.adjoin_induction with
  | mem y hy => rwa [Set.mem_singleton_iff.mp hy]
  | algebraMap a =>
    exact ⟨1, a, hq.one_notMem, by simp⟩
  | add y z _ _ ih jh =>
    obtain ⟨s, a, hs, ha⟩ := ih
    obtain ⟨t, b, ht, hb⟩ := jh
    refine ⟨s * t, t * a + s * b, fun h ↦ (hq.mem_or_mem h).elim hs ht, ?_⟩
    change i (s * t) * (y + z) - i (t * a + s * b) ∈ I
    rw [map_mul, map_add, map_mul, map_mul]
    convert I.add_mem (I.mul_mem_left (i t) ha) (I.mul_mem_left (i s) hb) using 1
    ring
  | mul y z _ _ ih jh =>
    obtain ⟨s, a, hs, ha⟩ := ih
    obtain ⟨t, b, ht, hb⟩ := jh
    refine ⟨s * t, a * b, fun h ↦ (hq.mem_or_mem h).elim hs ht, ?_⟩
    change i (s * t) * (y * z) - i (a * b) ∈ I
    rw [map_mul, map_mul]
    convert I.add_mem (I.mul_mem_left (i t * z) ha) (I.mul_mem_left (i a) hb) using 1
    ring

variable [Algebra.IsIntegral B R]

theorem ScalarFibre.restrict (E : Subalgebra B R) {q : Ideal B} {x : E}
    (hx : ScalarFibre q (x : R)) : ScalarFibre q x := by
  let i := algebraMap B E
  let j := algebraMap E R
  have hj : Function.Injective j := Subtype.val_injective
  have : Algebra.IsIntegral E R := Algebra.IsIntegral.tower_top B
  obtain ⟨s, a, hs, ha⟩ := hx
  refine ⟨s, a, hs, ?_⟩
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨hQ, hQp⟩
  obtain ⟨L, _, hL, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal R) (by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot j).mp hj]
    exact bot_le)
  have h : q.map (algebraMap B R) ≤ L := by
    rw [IsScalarTower.algebraMap_eq B E R, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact hQ.trans he.ge
  rw [← he, Ideal.under_def, Ideal.mem_comap, map_sub, map_mul]
  exact hL.isRadical (Ideal.radical_mono h ha)

/-- No global finiteness is needed. An individual element lying in the
base residue field on every reduced fibre comes from the base itself. -/
theorem integral_descent [IsReduced R] (hinj : Function.Injective (algebraMap B R))
    (hs : SwanSeminormal B) (x : R) (hf : ∀ (q : Ideal B) [q.IsPrime], ScalarFibre q x) :
    ∃ b, algebraMap B R b = x := by
  let E := Algebra.adjoin B {x}
  have hE : Module.Finite B E := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral (R := B) x)
  have hi : Function.Injective (algebraMap B E) :=
    fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have he : ∀ (q : Ideal B) [q.IsPrime] (y : E), ScalarFibre q y :=
    fun q _ y ↦ ScalarFibre.restrict E ((hf q).adjoin y.property)
  have : IsReduced E := by
    refine ⟨fun z hz ↦ Subtype.ext (IsReduced.eq_zero (z : R) ?_)⟩
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, congrArg Subtype.val hn⟩
  obtain ⟨a, ha⟩ := finite_descent hi hs he ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end ScottishTwenty.Descent
