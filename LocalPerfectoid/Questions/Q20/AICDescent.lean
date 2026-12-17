module
public import LocalPerfectoid.Questions.Q20.AICFibre
import Mathlib.Tactic.Ring

/-! # A finite subintegral Swan algebra over an absolutely integrally closed base

At a prime minimal over the conductor, clear one denominator to make each
generator a scalar modulo a single multiple by the prime. Elimination in
the finite spanning family gives a scalar outside the prime carrying the
whole algebra into the image of the base, which contradicts the choice of
the prime. The base map need not be injective.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B

private def scalarConductor (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Ideal B where
  carrier := {x | ∀ y, x * y ∈ (algebraMap A B).range}
  zero_mem' y := by simp
  add_mem' {x y} hx hy z := by
    rw [add_mul]
    exact (algebraMap A B).range.add_mem (hx z) (hy z)
  smul_mem' a x hx y := by
    rw [smul_eq_mul, mul_comm a x, mul_assoc]
    exact hx _

/-- A direct Nakayama argument in the original ring. -/
private lemma eliminate (q : Ideal A) [hq : q.IsPrime]
    (h : ∀ b : B, ∃ t : A, t ∉ q ∧ ∃ c a : A, a ∈ q ∧ ∃ z : B, j t * b = j c + j a * z)
    (S : Finset B) (r : A) (hr : r ∉ q)
    (hS : ∀ b : B, ∃ c : A, ∃ z ∈ Submodule.span A (S : Set B), j r * b = j c + z) :
    ∃ t : A, t ∉ q ∧ j t ∈ scalarConductor A B := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨r, hr, fun b ↦ ?_⟩
    obtain ⟨c, z, hz, he⟩ := hS b
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hz
    exact ⟨c, by rw [he, hz, add_zero]⟩
  | @insert x S hx ih =>
    have hrep (b : B) : ∃ c d : A, ∃ z ∈ Submodule.span A (S : Set B),
        j r * b = j c + j d * x + z := by
      obtain ⟨c, z, hz, he⟩ := hS b
      rw [Finset.coe_insert] at hz
      obtain ⟨d, w, hw, rfl⟩ := Submodule.mem_span_insert.mp hz
      exact ⟨c, d, w, hw, by rw [he, Algebra.smul_def, add_assoc]⟩
    obtain ⟨t, ht, c, a, ha, y, hy⟩ := h x
    obtain ⟨u, v, z, hz, he⟩ := hrep y
    let s := r * t - a * v
    have hs : s ∉ q := by
      intro hs
      have hr' : r * t ∈ q := by simpa [s] using q.add_mem hs (q.mul_mem_right v ha)
      exact (hq.mem_or_mem hr').elim hr ht
    have hsx : j s * x = j (r * c + a * u) + j a * z := by
      unfold s
      rw [map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
      linear_combination (j r) * hy + (j a) * he
    refine ih (s * r) (fun he ↦ (hq.mem_or_mem he).elim hs hr) (fun b ↦ ?_)
    obtain ⟨w, d, k, hk, hb⟩ := hrep b
    let N := Submodule.span A (S : Set B)
    refine ⟨s * w + d * (r * c + a * u), (d * a) • z + s • k,
      N.add_mem (N.smul_mem _ hz) (N.smul_mem _ hk), ?_⟩
    rw [map_mul, mul_assoc, hb, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def,
      map_mul]
    linear_combination (j d) * hsx

/-- A finite Swan algebra over an absolutely integrally closed base is a
quotient if geometric maps agreeing on the base agree everywhere. -/
theorem subintegral_surjective (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [IsAbsolutelyIntegrallyClosed A] (hs : SwanSeminormal B)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (f g : B →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A B) → f = g) :
    Function.Surjective (algebraMap A B) := by
  let i := algebraMap A B
  let J := scalarConductor A B
  have hJ : ∀ x ∈ J, x ∈ i.range := by
    intro x hx
    simpa only [mul_one] using (show x * 1 ∈ i.range from hx 1)
  suffices htop : J.comap i = ⊤ by
    have h1 : i 1 ∈ J := (Ideal.eq_top_iff_one _).mp htop
    intro b
    change b ∈ i.range
    simpa only [map_one, one_mul] using (show i 1 * b ∈ i.range from h1 b)
  by_contra hproper
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_minimalPrimes hproper
  have hqp : q.IsPrime := hq.1.1
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨t, ht, ht'⟩ := eliminate q (scalar_representative h hs J hJ q hq)
    S 1 hqp.one_notMem (fun b ↦ ⟨0, b, by rw [hS]; exact Submodule.mem_top, by simp⟩)
  exact ht (hq.1.2 ht')

end ScottishTwenty.Ordinary
end
