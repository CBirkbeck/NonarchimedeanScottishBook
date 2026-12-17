module

public import LocalPerfectoid.Questions.Q40.GradedTower
public import LocalPerfectoid.Questions.Q40.SmoothCoefficients

/-! # Mixed towers with a smooth coefficient system and a torus grading

The coefficient maps are constructed at the level of the completed
p-inverted colimit. All hypotheses on coefficients and homogeneous pieces
are tested before completing the coefficient tower.
-/

@[expose] public section
namespace ScottishForty.GradedTower
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace ScottishFive
open GoodReduction
open scoped nonZeroDivisors

/-- Smooth affine charts in the abelian direction, Laurent sections in the
toric direction. The shifts of the characters only have to hold after mapping
to the total ring. Both the level maps and the coefficient maps may have kernels. -/
theorem smooth_graded (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]
    [IsIntegralPerfectoid p R] (hr : (p:R) ∈ R⁰)
    {D : ℕ → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)] [∀ i, Algebra.Smooth R (D i)]
    (σ : ∀ i j : ℕ, i ≤ j → D i →+* D j) [DirectedSystem D (σ · · ·)]
    (hc : ∀ i j h r, σ i j h (algebraMap R (D i) r) = algebraMap R (D j) r)
    (hs : ∀ i (x : D i), ∃ (j : ℕ) (h : i ≤ j),
      Ideal.Quotient.mk (Ideal.span {(p:D j)}) (σ i j h x) ∈
        Algebra.adjoin R (Set.range fun z : D j ⧸ Ideal.span {(p:D j)} ↦ z^p))
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    (hb : IsPseudoUniformizer (p : B))
    (φ : ∀ i, D i →+* B)
    (hφ : ∀ i j h x, φ j (σ i j h x) = φ i x) (hu : ∀ i x, IsPowerBounded (φ i x))
    {Γ : Type} [AddCommGroup Γ] [DecidableEq Γ]
    {A : ℕ → Type} [∀ i, CommRing (A i)]
    (G : ∀ i, Γ → AddSubgroup (A i)) [∀ i, GradedRing (G i)]
    (f : ∀ i, A i →+* B)
    (h₀ : ∀ i, ∀ x ∈ G i 0, ∃ (k : ℕ) (a : D i), (p:B)^k * f i x = φ i a)
    (hd : Dense (⋃ i, Set.range (f i)))
    (hg : ∀ i x, IsPowerBounded (f i x) →
      ∀ d, IsPowerBounded (f i (GradedRing.proj (G i) d x)))
    (ht : ∀ i d, ∀ x ∈ G i d, ∃ y ∈ G (i+1) (p • d), f (i+1) y = f i x)
    (hf : ∀ i d, ∃ (m : ℕ) (u v : Fin m → A i),
      (∑ j, u j * v j = 1) ∧ (∀ j, IsPowerBounded (f i (u j * v j))) ∧
      ∀ j, v j ∈ G i (-d)) :
    IsPerfectoidTateRing p B := by
  have hreg (i) : (p:D i) ∈ (D i)⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := D i) hr
    change (p:R) • x = (p:R) • (0 : D i)
    rw [smul_zero,Algebra.smul_def,map_natCast,mul_comm]
    exact hx
  have hD := (smooth_tower p R hr D σ hc hs).2
  have := generic_perfectoid p _ (regular σ p hreg) hD
  obtain ⟨ρ,hρ,hρ'⟩ := coefficient_map p hb σ φ hφ hu
  apply perfectoid G f p ρ hρ _ hd hg ht hf
  intro i x hx
  obtain ⟨k,a,ha⟩ := h₀ i x hx
  exact hρ' i a k _ ha

end ScottishForty.GradedTower
