module
public import LocalPerfectoid.Questions.Q25.FiniteBasis
public import LocalPerfectoid.Questions.Q25.FinitenessDescent
public import LocalPerfectoid.Questions.Q25.LaurentJoin
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Finiteness over a strongly noetherian affinoid -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 1900000

variable {X Y : AdicSpace.{0}}

/-- Over the empty affinoid use the same chart with its unique map to
the source. This requires no choices of points or charts on the source. -/
theorem FiniteOn.empty_target (f : X ⟶ Y) (a : AffineOpen Y.obj) [IsEmpty (spa a.S.plus)] :
    FiniteOn f.hom a := by
  have : IsEmpty a.A := ‹IsEmpty (spa a.S.plus)›
  have hA : isSheafy a.A := isSheafy_of_isOpenImmersion Y.property.isSheafy a.j
  let W : Empty → Opens a.A := fun i ↦ nomatch i
  have hw : (⨆ i, W i) = ⊤ := eq_top_iff.mpr fun x _ ↦ isEmptyElim x
  let j : a.A ⟶ X.obj := glueMorphisms hA W hw (fun i ↦ nomatch i) (fun i ↦ nomatch i)
  let b : AffineOpen X.obj := {
    B := a.B
    S := a.S
    hS := a.hS
    Q := a.Q
    hQ := a.hQ
    j := j
    hj := PreAdicSpace.isOpenImmersion_of_isEmpty j hA X.property.isSheafy }
  refine ⟨b,𝟙 a.A,?_,?_,?_⟩
  · change Set.range j.base = _
    rw [Set.range_eq_empty j.base,Set.range_eq_empty a.j.base,Set.preimage_empty]
  · exact hom_ext_of_forall_exists_isOpenImmersion hA (fun x ↦ isEmptyElim x)
  · dsimp only [AffineOpen.pull,b]
    rw [presentationLimitHomPairHom_id]
    exact Pair.Hom.isFinite_id a.S

theorem AffineOpen.finite_neighbourhoods (a : AffineOpen Y.obj) (f : X ⟶ Y)
    (hf : AdicSpace.IsFinite f) (y : Y.obj) (hy : y ∈ a.U) :
    ∃ d : AffineOpen Y.obj, y ∈ d.U ∧ d.U ≤ a.U ∧ FiniteOn f.hom d := by
  refine finite_on_basis f hf y ?_ a.U hy
  obtain ⟨z,rfl⟩ := hy
  apply mapsTo_analyticPoints_of_isOpenImmersion a.j
  unfold aff
  rw [analyticPoints_presentationLimitPreAdicSpace_of_isTateRing]
  trivial

/-- A morphism finite in Tau Ceti's target-local sense restricts over
**any** complete strongly noetherian analytic affinoid open to a finite
map of affinoids. The new target can cross arbitrarily many of the
original target charts. The original presentations can be non-Tate. -/
theorem finite_on_strong (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (a : AffineOpen Y.obj) [IsStronglyNoetherian a.B] : FiniteOn f.hom a := by
  cases isEmpty_or_nonempty (spa a.S.plus) with
  | inl _ => exact FiniteOn.empty_target f a
  | inr _ =>
    exact FiniteOn.of_basis f.hom a
      (Binary.finite_laurent f.hom X.property.isSheafy) (a.finite_neighbourhoods f hf)

/-- The endomorphism case used for iterated pullbacks. -/
theorem finite_on_endo (f : X ⟶ X) (hf : AdicSpace.IsFinite f)
    (a : AffineOpen X.obj) [IsStronglyNoetherian a.B] : FiniteOn f.hom a :=
  FiniteOn.endomorphism f.hom a (Binary.finite_laurent f.hom X.property.isSheafy)
    (a.finite_neighbourhoods f hf)

end ScottishTwentyFive.Eventual.Rigid
end
