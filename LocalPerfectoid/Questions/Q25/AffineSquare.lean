module
public import LocalPerfectoid.Questions.Q25.FiniteSquare
public import LocalPerfectoid.Questions.Q25.AffineOpen

/-! # Finite morphisms over nested affinoid opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

set_option maxHeartbeats 2200000

namespace AffineOpen

variable {X Y : PreAdicSpace.{0}}

abbrev pull (a : AffineOpen X) (b : AffineOpen Y) (f : b.A ⟶ a.A) : a.S.Hom b.S :=
  presentationLimitHomPairHom a.Q b.Q a.S b.S a.hQ b.hQ f

/-- A square of actual affinoid opens with full preimage gives a
pushout tested against all complete sheafy Tate pairs. -/
theorem preimage_push (a b : AffineOpen Y) (u v : AffineOpen X)
    (l : b.A ⟶ a.A) (f : u.A ⟶ a.A) (g : v.A ⟶ b.A) (r : v.A ⟶ u.A)
    [IsOpenImmersion l] [IsOpenImmersion r] (hc : g ≫ l = r ≫ f)
    (hr : f.base ⁻¹' Set.range l.base ⊆ Set.range r.base) :
    Push (a.pull b l) (a.pull u f) (b.pull v g) (u.pull v r) := by
  intro K _ _ _ _ _ _ _ P hP χ ψ he
  obtain ⟨Q,hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le P.isRingOfIntegralElements.isOpen
  let K' := aff P Q hQ
  let i := presentationLimitPreAdicSpacePairComap b.Q Q b.hQ hQ (hP.isSheaf Q hQ) χ
  let j := presentationLimitPreAdicSpacePairComap u.Q Q u.hQ hQ (hP.isSheaf Q hQ) ψ
  have h : i ≫ l = j ≫ f := by
    apply (presentationLimitPreAdicSpaceHomEquiv a.Q Q a.S P a.hQ hQ (hP.isSheaf Q hQ)).injective
    unfold i j
    rw [presentationLimitPreAdicSpaceHomEquiv_apply,presentationLimitPreAdicSpaceHomEquiv_apply,
      presentationLimitHomPairHom_comp a.Q b.Q Q a.S b.S P a.hQ b.hQ hQ,
      presentationLimitHomPairHom_comp a.Q u.Q Q a.S u.S P a.hQ u.hQ hQ,
      presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap,
      presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    exact he
  have hj : Set.range j.base ⊆ Set.range r.base := by
    rintro _ ⟨x,rfl⟩
    exact hr ⟨i.base x,congrArg (fun y ↦ y.base x) h⟩
  let k := IsOpenImmersion.lift r j hj
  have hk : k ≫ r = j := IsOpenImmersion.lift_fac _ _ _
  have hk' : k ≫ g = i := by rw [←cancel_mono l,Category.assoc,hc,←Category.assoc,hk,h]
  let w := presentationLimitHomPairHom v.Q Q v.S P v.hQ hQ k
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · unfold w pull
    rw [←presentationLimitHomPairHom_comp,hk']
    exact presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap _ _ _ _ _ _ _ _
  · unfold w pull
    rw [←presentationLimitHomPairHom_comp,hk]
    exact presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap _ _ _ _ _ _ _ _
  · intro t ht
    let k' := presentationLimitPreAdicSpacePairComap v.Q Q v.hQ hQ (hP.isSheaf Q hQ) t
    have hj' : k' ≫ r = j := by
      apply (presentationLimitPreAdicSpaceHomEquiv u.Q Q u.S P u.hQ hQ (hP.isSheaf Q hQ)).injective
      unfold k' j
      rw [presentationLimitPreAdicSpaceHomEquiv_apply,presentationLimitPreAdicSpaceHomEquiv_apply,
        presentationLimitHomPairHom_comp u.Q v.Q Q u.S v.S P u.hQ v.hQ hQ,
        presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap,
        presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
      exact ht.2
    have hh : k = k' := by rw [←cancel_mono r,hk,hj']
    unfold w
    rw [hh]
    exact (presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap _ _ _ _ _ _ _ _).symm

end AffineOpen

end ScottishTwentyFive.Eventual.Rigid
end
