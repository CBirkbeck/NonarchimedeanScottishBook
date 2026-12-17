module
public import LocalPerfectoid.Questions.Q33.Mapping
public import LocalPerfectoid.Questions.Q33.Chart

/-! # Split maps on the actual structure presheaf of a controlled chart -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open Topology TopologicalSpace UniformSpace
open LocalPerfectoid.ScottishBook

variable {A C : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T0Space C] [IsHuberRing C]
    {Ap : Subring A} {Cp : Subring C}
    {P : PairOfDefinition A} {Q : PairOfDefinition C} {e : A →+* C} {r : C →+ A}
    {U W : Opens (spa Ap)} {V Z : Opens (spa Cp)}

set_option maxHeartbeats 1500000

theorem chart_comparison
    (ha : IsRingOfIntegralElements Ap) (hc : IsRingOfIntegralElements Cp)
    (he : Continuous e) (h1 : r 1 = 1) (hl : ∀ a b, r (e a * b) = a * r b)
    (hP : P.ringOfDefinition = ⊤) {B : ℕ}
    (hr : ∀ n b, b ∈ Q.idealImage (n+B) → r b ∈ P.idealImage n)
    (c : Chart P Q e U V) :
    Nonempty (Comparison e r (base P U) (base Q V)) := by
  obtain ⟨T,M,s,hT,hM,rfl,rfl,sub,control,_⟩ := c
  let S := Localization.Away s
  let R := Localization.Away (e s)
  let hden := P.hasDenominatorPower_of_isOpen_span T s S hT
  let hD := Q.hasDenominatorPower_of_isOpen_span M (e s) R hM
  let := P.locUniformSpace T s S hden
  have := P.isUniformAddGroup_locUniformSpace T s S hden
  have := P.isTopologicalRing_locUniformSpace T s S hden
  let := Q.locUniformSpace M (e s) R hD
  have := Q.isUniformAddGroup_locUniformSpace M (e s) R hD
  have := Q.isTopologicalRing_locUniformSpace M (e s) R hD
  obtain ⟨a,b,ca,cb,ba,_,fa⟩ := coords P ha T s hT
  obtain ⟨c,d,cc,cd,dc,ch,fc⟩ := coords Q hc M (e s) hM
  have := Q.isHuberRing_locUniformSpace M (e s) R hD
  have hs : IsUnit (((algebraMap C R).comp e) s) :=
    IsLocalization.Away.algebraMap_isUnit (e s)
  let j : S →+* R := IsLocalization.Away.lift s hs
  have hj : ∀ a, j (algebraMap A S a) = algebraMap C R (e a) :=
    IsLocalization.Away.lift_eq s hs
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded T s S hden j ?_ ?_
    · have hg : Continuous (algebraMap C R) := by
        rw [Q.locUniformSpace_toTopologicalSpace]
        exact Q.continuous_algebraMap_locTopology M (e s) R hD
      exact (hg.comp he).congr (fun a ↦ (hj a).symm)
    · intro f hf
      rw [Summand.map_divBy e s j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hD (sub f hf)
  obtain ⟨l,lc,ll⟩ := Summand.exists_localized e r hl s j hj
  have hlc : Continuous l := by
    rw [P.locUniformSpace_toTopologicalSpace,Q.locUniformSpace_toTopologicalSpace]
    exact continuous_localized P Q e T s M r j hj l lc ll hP control hr hden hD
  obtain ⟨m⟩ := compare_completion e r h1 _ _ j l hj lc ll hjc hlc
  apply transport e r _ _ a b c d ca cb cc cd ba dc ch
  have hfa : a.comp (base P (spaBasicOpen Ap T s)) =
      Completion.coeRingHom.comp (algebraMap A S) := RingHom.ext fa
  have hfc : c.comp (base Q (spaBasicOpen Cp M (e s))) =
      Completion.coeRingHom.comp (algebraMap C R) := RingHom.ext fc
  rw [hfa,hfc]
  exact m

end ScottishThirtyThree
end
