module
public import LocalPerfectoid.Questions.Q20.InvariantDescent
public import LocalPerfectoid.Questions.Q20.RootInvariants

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

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] in
/-- The monogenic assertion descends along every finite group quotient of
perfectoid coefficient rings. The action need not be free, and the scalar
extension need not be finite as a module. -/
theorem base_descent (F : A[X]) (hF : F.Monic) :
    let _ : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
    let _ : Module.Finite R (AdjoinRoot (F.map (algebraMap A R))) := (hF.map _).finite_adjoinRoot
    Statement p v hv (AdjoinRoot (F.map (algebraMap A R))) →
      Statement p w hw (AdjoinRoot F) := by
  intro _ _ h
  let C := AdjoinRoot F
  let D := AdjoinRoot (F.map (algebraMap A R))
  let B := ring C
  let E := ring D
  let : Algebra A B := ((algebraMap C B).comp (algebraMap A C)).toAlgebra
  let : Algebra R E := ((algebraMap D E).comp (algebraMap R D)).toAlgebra
  let : Algebra A E := ((algebraMap R E).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.trans C
  have : Algebra.IsIntegral R E := Algebra.IsIntegral.trans D
  have : Algebra.IsIntegral A E := Algebra.IsIntegral.trans R
  obtain ⟨i,act,comm,hi,hf,_⟩ := root_invariants p G he.injective F hF
  exact invariant_descent p G he w hw v hv i hi hf h

end ScottishTwenty.SwanObject
end
