module

public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.MetricCriterion
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative Čech criterion in mixed characteristic

This is a sufficient condition for the remaining sheafy form of Question 2,
not a proof that every sheafy or stably uniform presentation satisfies it.

Write `i : A → B` for restriction to a finite product of charts, and
`d₀ d₁ : B → C` for the two restrictions to a finite product of pairwise
overlaps. The assumptions below say explicitly that `A` is the equalizer,
its spectral norm is the restricted product norm, both overlap maps are
contractive, and every element in the image of `δ = d₀ - d₁` has a lift with
norm at most `c` times its norm. Crucially, the bound must satisfy
`c ^ p * |p| < 1` in the specified spectral norms.

The spectral norms are the gauges of compatible pseudouniformiser-root
systems. For Banach algebras over a perfectoid field they can all be chosen
from a common scalar root system. This choice fixes the norm normalization;
the proof does not silently replace an arbitrary norm by a spectral norm.
The assumptions that `A` is uniform, complete and has compatible scalar
roots are stated before perfectoidness of `A` is proved.

For an integral `a`, perfectoidness of `B` supplies `b` with `b ^ p = i(a)`
modulo `p`. The overlap discrepancy satisfies `|δb| ^ p ≤ |p|`. Correcting
it by the bounded lift gives an actual global element with Frobenius error
at most `c ^ p * |p| < 1`. The existing compatible-root metric criterion
then proves perfectoidness. It takes deeper roots of the scalar
pseudouniformiser, never exact roots of arbitrary mixed-characteristic
elements.

Strict exactness alone gives some finite constant `c`; it does not give the
displayed smallness inequality. This is the unresolved step if one tries to
apply this theorem to every mixed-characteristic instance of Question 2.

References: Kedlaya–Liu, *Relative p-adic Hodge theory: foundations*,
Remarks 3.6.12 and 3.6.27; Kedlaya, *Sheaves, stacks, and shtukas*,
Lemma 2.8.3 (the metric criterion).
-/

@[expose] public section

open TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question02.CechCriterion

variable {p : ℕ} [Fact p.Prime]

private theorem natCast_dvd_sub_pow_error {R : Type*} [CommRing R] (x y : R) :
    (p : R) ∣ (x - y) ^ p - (x ^ p - y ^ p) := by
  have h := add_pow_prime_eq (Fact.out : p.Prime) (x - y) y
  rw [sub_add_cancel] at h
  nth_rw 1 [h]
  refine ⟨-((x - y) * y * ∑ k ∈ Finset.Ioo 0 p,
    (x - y) ^ (k - 1) * y ^ (p - k - 1) * (↑(p.choose k / p) : R)), ?_⟩
  ring

section Gauge

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [IsTateRing R] [IsUniform R] (ϖ : PseudoUniformizerRoots p R)

omit [Fact p.Prime] in
private theorem gauge_sub_le (x y : R) :
    ϖ.gauge (x - y) ≤ max (ϖ.gauge x) (ϖ.gauge y) := by
  simpa only [sub_eq_add_neg, map_neg_eq_map] using ϖ.isNonarchimedean_gauge x (-y)

private theorem gauge_binomial_error {x y : R}
    (hx : ϖ.gauge x ≤ 1) (hy : ϖ.gauge y ≤ 1) :
    ϖ.gauge ((x - y) ^ p - (x ^ p - y ^ p)) ≤ ϖ.gauge (p : R) := by
  let x' : powerBoundedSubring R := ⟨x, ϖ.gauge_le_one_iff.mp hx⟩
  let y' : powerBoundedSubring R := ⟨y, ϖ.gauge_le_one_iff.mp hy⟩
  obtain ⟨e, he⟩ := natCast_dvd_sub_pow_error (p := p) x' y'
  have he' := congrArg (powerBoundedSubring R).subtype he
  change (x - y) ^ p - (x ^ p - y ^ p) = (p : R) * (e : R) at he'
  rw [he']
  exact (map_mul_le_mul ϖ.gauge _ _).trans
    (mul_le_of_le_one_right (apply_nonneg _ _) (ϖ.gauge_le_one_iff.mpr e.property))

end Gauge

section Equalizer

variable {A B C : Type*}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [IsUniform C] [CompleteSpace C] [T2Space C]
  [IsPerfectoidTateRing p B]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
/-- A small Čech lifting constant gives a uniform absolute bound on global
Frobenius error. All equalizer and norm hypotheses are explicit. In a finite
rational cover, `B` and `C` are the products of charts and overlaps. -/
theorem exists_approximate_root_of_cech_bound
    (ϖA : PseudoUniformizerRoots p A) (ϖB : PseudoUniformizerRoots p B)
    (ϖC : PseudoUniformizerRoots p C)
    (i : A →+* B) (d₀ d₁ : B →+* C)
    (hi : ∀ a, ϖB.gauge (i a) = ϖA.gauge a)
    (hd₀ : ∀ b, ϖC.gauge (d₀ b) ≤ ϖB.gauge b)
    (hd₁ : ∀ b, ϖC.gauge (d₁ b) ≤ ϖB.gauge b)
    (hcompat : ∀ a, d₀ (i a) = d₁ (i a))
    (hequalizer : ∀ b, d₀ b = d₁ b → ∃ a, i a = b)
    {c : ℝ} (hc : 1 ≤ c)
    (hlift : ∀ b : B, ∃ e : B,
      d₀ e - d₁ e = d₀ b - d₁ b ∧
        ϖB.gauge e ≤ c * ϖC.gauge (d₀ b - d₁ b))
    (hsmall : c ^ p * ϖB.gauge (p : B) < 1)
    (a : powerBoundedSubring A) :
    ∃ y : A, ϖA.gauge ((a : A) - y ^ p) ≤ c ^ p * ϖB.gauge (p : B) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hcPow : 1 ≤ c ^ p := one_le_pow₀ hc
  have hq : ϖB.gauge (p : B) ≤ c ^ p * ϖB.gauge (p : B) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcPow
      (apply_nonneg ϖB.gauge (p : B))
  have ha : ϖB.gauge (i (a : A)) ≤ 1 := by
    rw [hi]
    exact ϖA.gauge_le_one_iff.mpr a.property
  let a' : powerBoundedSubring B := ⟨i (a : A), ϖB.gauge_le_one_iff.mp ha⟩
  obtain ⟨b, e, he⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a'
  have hb : ϖB.gauge (b : B) ≤ 1 := ϖB.gauge_le_one_iff.mpr b.property
  have hroot : ϖB.gauge (i (a : A) - (b : B) ^ p) ≤ ϖB.gauge (p : B) := by
    have he' := congrArg (powerBoundedSubring B).subtype he
    change i (a : A) - (b : B) ^ p = (p : B) * (e : B) at he'
    rw [he']
    exact (map_mul_le_mul ϖB.gauge _ _).trans
      (mul_le_of_le_one_right (apply_nonneg _ _) (ϖB.gauge_le_one_iff.mpr e.property))
  have hpC : ϖC.gauge (p : C) ≤ ϖB.gauge (p : B) := by
    simpa only [map_natCast] using hd₀ (p : B)
  have hdiff : ϖC.gauge (d₀ (b : B) ^ p - d₁ (b : B) ^ p) ≤
      ϖB.gauge (p : B) := by
    have hrewrite : d₀ (b : B) ^ p - d₁ (b : B) ^ p =
        d₁ (i (a : A) - (b : B) ^ p) - d₀ (i (a : A) - (b : B) ^ p) := by
      rw [map_sub, map_sub, map_pow, map_pow, hcompat]
      ring
    rw [hrewrite]
    exact (gauge_sub_le ϖC _ _).trans <| max_le
      ((hd₁ _).trans hroot) ((hd₀ _).trans hroot)
  have hdiscrepancy : ϖC.gauge (d₀ (b : B) - d₁ (b : B)) ^ p ≤
      ϖB.gauge (p : B) := by
    rw [← ϖC.isPowMul_gauge _ hp]
    have hbinom := gauge_binomial_error ϖC ((hd₀ _).trans hb) ((hd₁ _).trans hb)
    have hadd := ϖC.isNonarchimedean_gauge
      ((d₀ (b : B) - d₁ (b : B)) ^ p -
        (d₀ (b : B) ^ p - d₁ (b : B) ^ p))
      (d₀ (b : B) ^ p - d₁ (b : B) ^ p)
    rw [sub_add_cancel] at hadd
    exact hadd.trans (max_le (hbinom.trans hpC) hdiff)
  obtain ⟨z, hz, hzn⟩ := hlift (b : B)
  have hzPow : ϖB.gauge z ^ p ≤ c ^ p * ϖB.gauge (p : B) := by
    calc
      ϖB.gauge z ^ p ≤ (c * ϖC.gauge (d₀ (b : B) - d₁ (b : B))) ^ p := by
        gcongr
      _ = c ^ p * ϖC.gauge (d₀ (b : B) - d₁ (b : B)) ^ p := mul_pow _ _ _
      _ ≤ c ^ p * ϖB.gauge (p : B) := by gcongr
  have hzUnit : ϖB.gauge z ≤ 1 :=
    (lt_of_pow_lt_pow_left₀ p zero_le_one (by simpa using hzPow.trans_lt hsmall)).le
  have hclosed : d₀ ((b : B) - z) = d₁ ((b : B) - z) := by
    rw [map_sub, map_sub]
    linear_combination -hz
  obtain ⟨y, hy⟩ := hequalizer ((b : B) - z) hclosed
  refine ⟨y, ?_⟩
  rw [← hi, map_sub, map_pow, hy]
  have hbinom := gauge_binomial_error ϖB hb hzUnit
  have hidentity : i (a : A) - ((b : B) - z) ^ p =
      (i (a : A) - (b : B) ^ p) +
        (z ^ p - (((b : B) - z) ^ p - ((b : B) ^ p - z ^ p))) := by ring
  rw [hidentity]
  apply (ϖB.isNonarchimedean_gauge _ _).trans
  refine max_le (hroot.trans hq) ((gauge_sub_le ϖB _ _).trans (max_le ?_ (hbinom.trans hq)))
  rwa [ϖB.isPowMul_gauge _ hp]

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
/-- Perfectoidness descends across an isometric equalizer of contractive ring
maps when the Čech lifting constant `c` satisfies `c ^ p * |p| < 1`.
This theorem does not infer that quantitative bound from sheafiness. -/
theorem perfectoid_of_small_cech_lifting
    (ϖA : PseudoUniformizerRoots p A) (ϖB : PseudoUniformizerRoots p B)
    (ϖC : PseudoUniformizerRoots p C)
    (i : A →+* B) (d₀ d₁ : B →+* C)
    (hi : ∀ a, ϖB.gauge (i a) = ϖA.gauge a)
    (hd₀ : ∀ b, ϖC.gauge (d₀ b) ≤ ϖB.gauge b)
    (hd₁ : ∀ b, ϖC.gauge (d₁ b) ≤ ϖB.gauge b)
    (hcompat : ∀ a, d₀ (i a) = d₁ (i a))
    (hequalizer : ∀ b, d₀ b = d₁ b → ∃ a, i a = b)
    {c : ℝ} (hc : 1 ≤ c)
    (hlift : ∀ b : B, ∃ e : B,
      d₀ e - d₁ e = d₀ b - d₁ b ∧
        ϖB.gauge e ≤ c * ϖC.gauge (d₀ b - d₁ b))
    (hsmall : c ^ p * ϖB.gauge (p : B) < 1) :
    IsPerfectoidTateRing p A := by
  apply ϖA.isPerfectoidTateRing_of_exists_gauge_sub_pow_le
    (Fact.out : p.Prime).one_lt hsmall
  exact exists_approximate_root_of_cech_bound ϖA ϖB ϖC i d₀ d₁
    hi hd₀ hd₁ hcompat hequalizer hc hlift hsmall

end Equalizer

end ScottishBook.Question02.CechCriterion
