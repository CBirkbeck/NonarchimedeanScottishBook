module
public import LocalPerfectoid.Questions.Q33.Natural
public import LocalPerfectoid.Questions.Q33.Sheaf
public import LocalPerfectoid.Questions.Q33.Lift

/-! # Sheafiness of an adic ring by a filtered module retraction from a Tate ring -/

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

set_option maxHeartbeats 1600000

/-- No adicity assumption on the map to the Tate ring is needed.
An additive shift of the filtration on the projection is allowed. -/
theorem sheafy_of_filtered_retraction
    (ha : IsRingOfIntegralElements Ap) (hc : IsSheafyForEveryPresentation Cp)
    (he : Continuous e) (hp : ∀ a ∈ Ap, e a ∈ Cp)
    {t : C} (ht : IsPseudoUniformizer t) (hQ : t ∈ Q.idealImage 1)
    (h1 : r 1 = 1) (hl : ∀ a b, r (e a * b) = a * r b)
    (hP : P.ringOfDefinition = ⊤) {B : ℕ}
    (hr : ∀ n b, b ∈ Q.idealImage (n+B) → r b ∈ P.idealImage n) :
    IsSheafyForEveryPresentation Ap := by
  apply sheafy_of_lifts P Q ha hc
  intro W ι U hW hU hcov
  obtain ⟨Z,V,hV,⟨c⟩,d⟩ := chart_cover P Q e he hp ht hQ hW hU hcov
  have hC := hc.isRingOfIntegralElements
  let D i := (d i).some
  obtain ⟨m⟩ := chart_comparison ha hC he h1 hl hP hr c
  let n i := (chart_comparison ha hC he h1 hl hP hr (D i)).some
  refine ⟨Z,V,hV,⟨⟨m.toSplit,fun i ↦ (n i).toSplit,?_,?_,?_⟩⟩⟩
  · exact fun i ↦ push_res ha hC c m (n i) ((le_iSup U i).trans_eq hcov) ((le_iSup V i).trans_eq hV)
  · exact fun i ↦ pull_res ha hC c m (n i) ((le_iSup U i).trans_eq hcov) ((le_iSup V i).trans_eq hV)
  · intro i j x y hxy
    obtain ⟨w⟩ := chart_comparison ha hC he h1 hl hP hr ((D i).inf (D j))
    change res Q (inf_le_left : V i ⊓ V j ≤ V i) ((n i).push x) =
      res Q (inf_le_right : V i ⊓ V j ≤ V j) ((n j).push y)
    rw [push_res ha hC (D i) (n i) w inf_le_left inf_le_left,
        push_res ha hC (D j) (n j) w inf_le_right inf_le_right]
    exact congrArg w.push hxy

end ScottishThirtyThree
end
