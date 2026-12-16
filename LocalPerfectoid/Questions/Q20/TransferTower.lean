module
public import LocalPerfectoid.Questions.Q20.Transfer

/-! # Uniform completion under a finite group quotient of the coefficient ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] [Algebra A R]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G R] [ContinuousConstSMul G R]
    [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    (he : IsEmbedding (algebraMap A R))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))
    (v : powerBoundedSubring R) (hv : IsPseudoUniformizer (v:R))

include G he

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R]
  [SMulCommClass G A R] in
theorem transfer_tower {E : Type} [CommRing E] [Algebra R E] [Algebra.IsIntegral R E]
    [Algebra A E] [IsScalarTower A R E] [Algebra.IsIntegral A E]
    (h : PerfectoidCompletion E v p hv) : PerfectoidCompletion E w p hw := by
  have hi : ∀ x : powerBoundedSubring R, IsIntegral (powerBoundedSubring A) x.val :=
    Solvable.integral_intermediate (K := R) G he (show IsEmbedding (algebraMap R R) from .id)
  exact Solvable.tower_any he.continuous hi v hv h w hw

end ScottishTwenty.SwanObject
end
