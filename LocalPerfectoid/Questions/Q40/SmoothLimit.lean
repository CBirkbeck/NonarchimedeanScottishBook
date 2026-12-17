module

public import LocalPerfectoid.Questions.Q40.GenericCone

/-! # Perfectoid affine tilde-limits for smooth integral towers -/

@[expose] public section
namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.Perfectoid CategoryTheory UniformSpace
open LocalPerfectoid.Fibres ScottishFive
open scoped nonZeroDivisors

/-- The affine good reduction theorem. A function need only come from
relative Frobenius after passing to some later special fibre. The conclusion
uses the completed localization of the integral colimit and the actual
adic maps induced by the same dense family of ring homomorphisms. -/
theorem smooth_limit (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]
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
    let D := Completion (TateModel p (DirectLimit B σ))
    IsPerfectoidTateRing p D ∧ Dense (⋃ i, Set.range (genericLevel p σ i)) ∧
    ∃ (hs : ∀ i, IsStablyUniform (TateModel p (B i))) (hu : IsStablyUniform D),
      PerfectoidAtlas (topSpace p σ hu).obj ∧
      (∀ i j (h : i ≤ j), projection p σ hs hu j ≫ pull p σ hs i j h =
        projection p σ hs hu i) ∧
      ∃ e : (topSpace p σ hu).obj ≃ₜ SpacePaths p σ hs,
        ∀ x i, (e x).val i = (projection p σ hs hu i).hom.base x := by
  have hb (i) : (p : B i) ∈ (B i)⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B i) hr
    change (p : R) • x = (p : R) • (0 : B i)
    rw [smul_zero, Algebra.smul_def, map_natCast, mul_comm]
    exact hx
  obtain ⟨_, hpD, hbD⟩ := smooth_stages p R hr B σ hc hs hproj hff
  have ht := generic_perfectoid p _ (regular σ p hb) hpD
  have hu := LocalPerfectoid.ScottishBook.Step.stable p (Completion (TateModel p (DirectLimit B σ)))
  have hv (i) := (generic_stable p _ (hb i) (hbD i)).1
  exact ⟨ht, generic_dense p σ, hv, hu, top_atlas p σ hu ht, projection_comp p σ hv hu,
    coneHomeomorph p σ hv hu, coneHomeomorph_apply p σ hv hu⟩

end ScottishForty.GoodReduction
