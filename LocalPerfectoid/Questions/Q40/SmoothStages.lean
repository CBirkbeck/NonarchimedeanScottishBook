module

public import LocalPerfectoid.Questions.Q40.CompletedSplit
public import LocalPerfectoid.Questions.Q40.StageSplit

/-! # Smooth towers with projective faithfully flat transitions

The special-fibre condition makes the completed direct limit perfectoid.
Integral retractions then give stable uniformity and sheafiness at every
finite level, including towers of degree divisible by p.
-/

@[expose] public section
namespace ScottishForty.GoodReduction
open TauCeti.Perfectoid
open scoped nonZeroDivisors

theorem smooth_stages (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]
    [IsIntegralPerfectoid p R] (hr : (p : R) ∈ R⁰)
    (B : ℕ → Type) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, Algebra.Smooth R (B i)]
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]
    (hc : ∀ i j h r, σ i j h (algebraMap R (B i) r) = algebraMap R (B j) r)
    (hs : ∀ i (x : B i), ∃ (j : ℕ) (h : i ≤ j),
      Ideal.Quotient.mk (Ideal.span {(p : B j)}) (σ i j h x) ∈
        Algebra.adjoin R (Set.range fun z : B j ⧸ Ideal.span {(p : B j)} ↦ z ^ p))
    (hproj : ∀ i, letI := (σ i (i + 1) (Nat.le_succ i)).toAlgebra;
                   Module.Projective (B i) (B (i + 1)))
    (hff : ∀ i, (σ i (i + 1) (Nat.le_succ i)).FaithfullyFlat) :
    let D := AdicCompletion (Ideal.span {(p : DirectLimit B σ)}) (DirectLimit B σ)
    IsIntegralPerfectoid p D ∧ PerfectoidFibre p D ∧
      ∀ i, StableFibre p (AdicCompletion (Ideal.span {(p : B i)}) (B i)) := by
  have hb (i) : (p : B i) ∈ (B i)⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B i) hr
    change (p : R) • x = (p : R) • (0 : B i)
    rw [smul_zero, Algebra.smul_def, map_natCast, mul_comm]
    exact hx
  obtain ⟨hD, hP⟩ := smooth_tower p R hr B σ hc hs
  refine ⟨hD, hP, fun i ↦ ?_⟩
  obtain ⟨r, h1, hl⟩ := stage_split_projective σ hproj hff i
  exact stable_completed p (hb i) (DirectLimit.Ring.of B σ i) r h1 hl hP

end ScottishForty.GoodReduction
