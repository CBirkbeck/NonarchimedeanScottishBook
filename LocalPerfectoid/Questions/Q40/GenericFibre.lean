module

public import LocalPerfectoid.Questions.Q40.SmoothStages
public import LocalPerfectoid.Questions.Q05.FiveCompleted
public import LocalPerfectoid.Questions.Q05.FiveTransport

/-! # Completing after passing to the generic fibre -/

@[expose] public section
namespace ScottishForty.GoodReduction
open TauCeti.Perfectoid TauCeti.Huber ScottishFive UniformSpace
open scoped nonZeroDivisors

variable (p : ℕ) (A : Type) [CommRing A]

local notation "C" => AdicCompletion (Ideal.span {(p : A)}) A

theorem generic_perfectoid [Fact p.Prime] (ha : (p : A) ∈ A⁰)
    (h : PerfectoidFibre p C) : IsPerfectoidTateRing p (Completion (TateModel p A)) := by
  obtain ⟨hc, ht, hp⟩ := h
  have : CompleteSpace (TateModel p C) := hc
  have : T2Space (TateModel p C) := ht
  have : IsPerfectoidTateRing p (TateModel p C) := hp
  let u := TateModel.completedEquiv p A ha (RingEquiv.refl C)
  exact IsPerfectoidTateRing.of_ringEquiv u.symm.toAlgEquiv.toRingEquiv u.symm.continuous
    u.continuous

theorem generic_stable (ha : (p : A) ∈ A⁰) (h : StableFibre p C) :
    IsStablyUniform (TateModel p A) ∧ IsSheafyRing (TateModel p A) ∧
    IsStablyUniform (Completion (TateModel p A)) ∧ IsSheafyRing (Completion (TateModel p A)) := by
  obtain ⟨_, _, hu, _⟩ := h
  let u := TateModel.completedEquiv p A ha (RingEquiv.refl C)
  have : IsStablyUniform (Completion (TateModel p A)) :=
    (isStablyUniform_iff_of_ringEquiv u.toAlgEquiv.toRingEquiv u.continuous
      u.symm.continuous).mpr hu
  have : IsStablyUniform (TateModel p A) := isStablyUniform_completion_iff.mp this
  exact ⟨this, isSheafyRing_of_isStablyUniform, inferInstance, isSheafyRing_of_isStablyUniform⟩

end ScottishForty.GoodReduction
