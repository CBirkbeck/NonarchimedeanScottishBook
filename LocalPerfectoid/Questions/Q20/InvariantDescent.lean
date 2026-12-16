module
public import LocalPerfectoid.Questions.Q20.TransferTower
public import LocalPerfectoid.Questions.Q20.FixedCompletion

/-! # Descending perfectoidness through two compatible finite group quotients -/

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
/-- Shrinking the coefficient ring and passing to invariants commute for the
purpose of perfectoid completion. No freeness on either spectrum is assumed. -/
theorem invariant_descent {B E : Type}
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing E] [Algebra R E] [Algebra.IsIntegral R E]
    [Algebra A E] [IsScalarTower A R E] [Algebra.IsIntegral A E]
    [MulSemiringAction G E] [SMulCommClass G A E]
    (i : B →ₐ[A] E) (hi : Injective i)
    (hf : ∀ x : E, (∀ g : G, g • x = x) ↔ x ∈ i.range)
    (h : PerfectoidCompletion E v p hv) : PerfectoidCompletion B w p hw :=
  of_fixed p w hw G i hi hf (Solvable.fixed_completion G
    (transfer_tower p G he w hw v hv h))

end ScottishTwenty.SwanObject
end
