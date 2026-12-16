module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.IntegralTower

/-! # Passing from an integral algebra to its Swan seminormalization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

variable {B D : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

/-- A subintegral enlargement preserves perfectoid uniform completion. -/
theorem pass_subintegral (j : D →ₐ[A] B) (hj : Subintegral j.toRingHom)
    (h : PerfectoidCompletion D w p hw) : PerfectoidCompletion B w p hw := by
  apply Image.generated w hw (j '' Set.univ)
  · rintro _ ⟨d,_,rfl⟩
    exact ⟨D,_,_,_,j,h,d,rfl⟩
  rw [Algebra.adjoin_image,Algebra.adjoin_univ,Algebra.map_top]
  intro q hq b
  exact hj.scalar_map (RingHom.id B) j.rangeRestrict.toRingHom (fun _ ↦ rfl) b q

theorem of_completion (h : PerfectoidCompletion D w p hw) : Statement p w hw D := by
  let B := ring D
  let : Algebra A B := ((algebraMap D B).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.trans D
  exact pass_subintegral p w hw (IsScalarTower.toAlgHom A D B) (subintegral D) h

end ScottishTwenty.SwanObject
end
