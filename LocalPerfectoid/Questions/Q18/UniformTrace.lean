module
public import LocalPerfectoid.Questions.Q18.UniformTower
public import LocalPerfectoid.Questions.Q18.AnyPrime

/-! # Trace criterion for the spectral completion of nonuniform towers -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- Transition between the separated spectral completions of two levels. -/
def uniformMap (i j : ℕ) (h : i ≤ j) :
    Uniformization (A i) →+* Uniformization (A j) :=
  Uniformization.lift ((toUniformization (A j)).comp (σ i j h))
    (continuous_toUniformization.comp (hi i j h).continuous)

theorem uniform_compatible (i j : ℕ) (h : i ≤ j) :
    (uniformInclusion σ hi hπ j).comp (uniformMap σ hi i j h) = uniformInclusion σ hi hπ i := by
  refine Uniformization.ringHom_ext ((uniform_closed σ hi hπ j).continuous.comp
    (Uniformization.continuous_lift _ _)) (uniform_closed σ hi hπ i).continuous ?_
  ext x
  simp only [RingHom.comp_apply, uniformMap, Uniformization.lift_toUniformization,
    uniformInclusion_apply]
  exact DFunLike.congr_fun (compatible σ hi hπ i j h) x

theorem uniform_dense : Dense (⋃ i, Set.range (uniformInclusion σ hi hπ i)) := by
  apply Dense.mono _ (dense σ hi hπ)
  intro y hy
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨i, _, uniformInclusion_apply σ hi hπ i a⟩

/-- No uniformity, completeness or separation hypothesis on the stages.
The left side uses the original direct-limit topology throughout. -/
theorem uniform_trace_iff (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p (Limit σ hi hπ) ↔
      TraceCriterion p (fun i ↦ Uniformization (A i)) (uniformMap σ hi) := by
  have := uniform_col σ hi hπ
  exact perfectoid_iff_traceCriterion_any p _ (uniformMap σ hi)
    (uniformInclusion σ hi hπ) (uniform_closed σ hi hπ)
    (fun i j h x ↦ DFunLike.congr_fun (uniform_compatible σ hi hπ i j h) x)
    (uniform_dense σ hi hπ)

end ScottishEighteen.Analytic

namespace ScottishEighteen.Frames
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Matrix
open CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory TauCeti.FiniteEtaleScheme
open scoped FintypeCatDiscrete

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))] {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A]

variable {π : A} (hπ : IsPseudoUniformizer π)

/-- The full frame tower of a continuous representation over any connected
Tate base. This includes nonreduced bases. -/
theorem uniform_trace_iff :
    IsPerfectoidTateRing p (Total x ρ hc hπ) ↔
      TraceCriterion p (fun i ↦ Uniformization (Ring x ρ hc i))
        (Analytic.uniformMap (map x ρ hc) (embedding x ρ hc)) :=
  Analytic.uniform_trace_iff _ _ _ p

end ScottishEighteen.Frames
end
