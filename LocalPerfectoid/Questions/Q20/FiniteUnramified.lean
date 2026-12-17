module
public import LocalPerfectoid.Questions.Q20.UnramifiedPresentation
public import LocalPerfectoid.Questions.Q20.ProjectiveQuotient
public import LocalPerfectoid.Questions.Q20.PresentedTopology
public import LocalPerfectoid.Questions.Q20.DenseSquare
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Finite unramified algebras of finite presentation over a perfectoid Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open TensorProduct
set_option maxHeartbeats 2000000

variable (p : ℕ) [Fact p.Prime] (A B : Type)
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]
    [Module.FinitePresentation A B] [IsReduced B]

include p in
private theorem split_diagonal {D : Type} [CommRing D] [Algebra A D]
    [Module.Finite A D] [Module.Free A D]
    [TopologicalSpace B] [IsTopologicalRing B] [IsModuleTopology A B] [T2Space B]
    (q : D →ₐ[A] B) (hq : Surjective q) (e : D ⊗[A] D)
    (he : ∀ x : D, (x ⊗ₜ[A] 1)*e = (1 ⊗ₜ[A] x)*e)
    (he' : q (LinearMap.mul' A D e) = 1) : Module.Projective A B := by
  let := moduleTopology A D
  have : IsModuleTopology A D := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A D
  let := IsTopologicalAddGroup.rightUniformSpace D
  have : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  have : IsTateRing D := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨_,_⟩ := (isNaturallyComplete_iff (A := A) (M := D)).mp
    IsNaturallyComplete.of_projective
  obtain ⟨P,_,_,_,_,_,_,_,_,g,hg,ht⟩ := present_diagonal_over p q hq e he he'
  have hc : IsClosed (RingHom.ker g : Set P) :=
    isClosed_singleton.preimage hg.continuous
  have hr : (RingHom.ker g).IsRadical :=
    (RingHom.ker_isRadical_iff_reduced_of_surjective hg.surjective).mpr inferInstance
  exact projective_of_dense q hq (Interpolated.dense q.toRingHom g ht
    (Double.dense_square p (RingHom.ker g) hc hr))

include p in
/-- In a finite presentation, reducedness and formal unramifiedness
force the missing flatness. -/
theorem fp_etale_of_unramified [Algebra.FormallyUnramified A B] :
    Algebra.Etale A B := by
  let := moduleTopology A B
  have : IsModuleTopology A B := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A B
  have : T2Space B := (naturally_complete A B).t2Space
  obtain ⟨ι,hι,d,F,q,hd,hF,hq,e,he,he'⟩ := jacobian_data A B
  obtain ⟨hfree,hfin⟩ := groebner F d hd hF
  have := split_diagonal p A B q hq e he he'
  exact Algebra.Etale.of_formallyUnramified_of_flat

end ScottishTwenty.Ordinary
end
