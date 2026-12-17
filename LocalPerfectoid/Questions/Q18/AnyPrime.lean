module
public import LocalPerfectoid.Questions.Q18.TowerModulus
public import LocalPerfectoid.Questions.Q18.Adic

/-! # The trace criterion without a field of scalars or a characteristic hypothesis -/

@[expose] public section
noncomputable section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

/-- Power-multiplicativity on the finite levels suffices. -/
theorem perfectoid_iff_spectral_any (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
    [∀ i, NormedCommRing (A i)] [∀ i, IsTateRing (A i)] [∀ i, CompleteSpace (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
    {B : Type} [NormedCommRing B] [IsTateRing B] [CompleteSpace B]
    (ι : ∀ i, A i →+* B)
    (hι : ∀ i, Isometry (ι i)) (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))) :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ := by
  have hpm : IsPowMul (‖·‖ : B → ℝ) := by
    intro x n hn
    let S := {b : B | ‖b ^ n‖ = ‖b‖ ^ n}
    have hc : IsClosed S :=
      isClosed_eq (continuous_id.pow n).norm (continuous_id.norm.pow n)
    apply closure_minimal _ hc (hd x)
    intro b hb
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hb
    change ‖ι i a ^ n‖ = ‖ι i a‖ ^ n
    rw [← map_pow, (hι i).norm_map_of_map_zero (map_zero _),
      (hι i).norm_map_of_map_zero (map_zero _)]
    exact hA i a hn
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have : IsUniform B := IsUniform.of_isPowMul hw hpm
  exact perfectoid_iff_traceCriterion_any p A σ ι (fun i ↦ (hι i).isClosedEmbedding) hσ hd

namespace Tower

variable {A : ℕ → Type} [∀ i, NormedCommRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hs : ∀ i j h, Isometry (σ i j h))

variable [∀ i, IsUltrametricDist (A i)] [∀ i, IsTateRing (A i)]

/-- The perfectoidness of the completed tower is tested entirely at finite levels. -/
theorem perfectoid_iff_any [∀ i, CompleteSpace (A i)] (p : ℕ) [Fact p.Prime]
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ)) :
    IsPerfectoidTateRing p (Limit σ hs) ↔ TraceCriterion p A σ :=
  perfectoid_iff_spectral_any p A σ hA (inclusion σ hs)
    (isometry_inclusion σ hs) (compatible σ hs) (dense σ hs)

end Tower

namespace Analytic

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)

variable [∀ i, IsUniform (A i)]

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T0Space (A i)]

/-- The topology on the finite stages suffices, without any norms. -/
theorem perfectoid_iff_any (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p (Limit σ hi hπ) ↔ TraceCriterion p A σ := by
  exact perfectoid_iff_traceCriterion_any p A σ (inclusion σ hi hπ) (closed σ hi hπ)
    (fun i j h a ↦ DFunLike.congr_fun (compatible σ hi hπ i j h) a) (dense σ hi hπ)

end Analytic

open CategoryTheory Matrix AlgebraicGeometry TauCeti.FiniteEtaleScheme
open scoped FintypeCatDiscrete

namespace Frames
variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))] {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]

variable {π : A} (hπ : IsPseudoUniformizer π)

theorem perfectoid_iff_any [IsUniform A] :
    IsPerfectoidTateRing p (Total x ρ hc hπ) ↔
      TraceCriterion p (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc) := by
  exact Analytic.perfectoid_iff_any _ _ _ p

end Frames

namespace Affinoid

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A)
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

variable [ConnectedSpace (Spec (.of A))]

variable {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable {π : A} (hπ : IsPseudoUniformizer π)

theorem perfectoid_iff_any :
    Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ) ↔ TraceCriterion p
      (fun i ↦ ↥(algebra S x ρ hc i).obj)
      (Frames.map x (algebraic S x ρ) (entries S x ρ hc)) := by
  have : IsUniform A := IsStablyUniform.isUniform
  exact Frames.perfectoid_iff_any x (algebraic S x ρ) (entries S x ρ hc) hπ

end Affinoid
end ScottishEighteen
end
