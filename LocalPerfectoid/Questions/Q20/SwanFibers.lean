module
public import LocalPerfectoid.Questions.Q20.HorizontalGeometric
public import LocalPerfectoid.Questions.Q20.VerticalRadical
public import LocalPerfectoid.Questions.Q20.VerticalPower
public import LocalPerfectoid.Questions.Q20.UnramifiedSwan

/-! # Geometric fibres and the ordinary completion criterion for a Swan algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TensorProduct TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace

variable (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
  [CommRing B] [Algebra A B]

section Integral
variable [Algebra.IsIntegral A B]
include p A

theorem fiber_swan (hs : SwanSeminormal B)
    (q : Ideal A) [hq : q.IsPrime] : IsReduced (q.Fiber B) := by
  by_cases h : (p : A) ∈ q
  · apply fiber_reduced_of_mul
    intro b hb
    exact ⟨1, hq.one_notMem, by
      rw [map_one, one_mul]
      exact Content.vertical_radical hs (vertical_power p (A := A) hs) q h hb⟩
  exact horizontal_fiber p hs q h

/-- All field-valued fibres, even for infinite integral Swan algebras. -/
theorem swan_field (hs : SwanSeminormal B) (K : Type*) [Field K] [Algebra A K] :
    IsReduced (K ⊗[A] B) :=
  fields_of_reduced_fibers p (fiber_swan p A B hs) K

theorem geometrically_reduced_swan (hs : SwanSeminormal B) :
    Algebra.IsGeometricallyReduced A B :=
  geometric_of_reduced_fibers p (fiber_swan p A B hs)

end Integral

variable [Module.Finite A B]
include p A

/-- A finite Swan algebra is unramified, with no module-topology assumption. -/
theorem finite_swan_unramified (hs : SwanSeminormal B) :
    Algebra.FormallyUnramified A B := by
  let := moduleTopology A B
  have : IsModuleTopology A B := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A B
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : IsTateRing B := IsTateRing.of_isModuleTopology (A := A)
  have : IsReduced B := reduced_of_swan hs
  exact (reduced_iff p A B).mp ((fibers_iff p A B).mpr (fiber_swan p A B hs))

theorem finite_swan_iff :
    SwanSeminormal B ↔ IsReduced B ∧ Algebra.FormallyUnramified A B := by
  refine ⟨fun h ↦ ⟨reduced_of_swan h, finite_swan_unramified p A B h⟩, ?_⟩
  rintro ⟨_, _⟩
  exact swan_of_reduced_unramified p A

/-- Reducedness plus the algebraic Swan condition on the quotient is
automatic for every radical quotient of a finite Swan algebra. -/
theorem finite_swan_quotient (hs : SwanSeminormal B) (I : Ideal B) (hi : I.IsRadical) :
    SwanSeminormal (B ⧸ I) := by
  have := finite_swan_unramified p A B hs
  have := (Ideal.isRadical_iff_quotient_reduced _).mp hi
  exact reduced_target_swan p A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [IsModuleTopology A B]

/-- Perfectoidness for the ordinary separated completion, even when
zero is not closed in the finite module topology. -/
theorem finite_swan_completion (hs : SwanSeminormal B) :
    IsPerfectoidTateRing p (Completion B) :=
  (swan_completion_iff p A B hs).mpr (finite_swan_unramified p A B hs)

theorem finite_reduced_completion_iff [IsReduced B] :
    IsPerfectoidTateRing p (Completion B) ↔ SwanSeminormal B := by
  rw [reduced_iff p A B, finite_swan_iff p A B]
  exact (and_iff_right (show IsReduced B from inferInstance)).symm

end ScottishTwenty.Ordinary
end
