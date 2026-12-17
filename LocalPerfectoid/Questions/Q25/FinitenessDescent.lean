module
public import LocalPerfectoid.Questions.Q25.ChartDescent
public import LocalPerfectoid.Questions.Q25.ShrinkFinite
public import LocalPerfectoid.Questions.Q25.FiniteCuts
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-! # Finiteness on complete strongly noetherian charts by binary descent -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq

open ScottishNine.LaurentTree
variable {X Y : PreAdicSpace.{0}}

/-- The finite-model property propagates from a basis of neighborhoods
to a strongly noetherian affinoid once it descends on Laurent cuts. -/
theorem FiniteOn.of_basis (f : X ⟶ Y) (b : AffineOpen Y)
    [IsStronglyNoetherian b.B] [Nonempty (spa b.S.plus)]
    (h : ∀ (a : AffineOpen Y) [IsStronglyNoetherian a.B] (x : a.B),
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x ≤ 1} →
        FiniteOn f d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | 1 ≤ z.val.valuation x} →
        FiniteOn f d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x = 1} →
        FiniteOn f d) → FiniteOn f a)
    (hloc : ∀ y ∈ b.U, ∃ d : AffineOpen Y, y ∈ d.U ∧ d.U ≤ b.U ∧ FiniteOn f d) :
    FiniteOn f b := by
  apply b.chart_descent (FiniteOn f) h
  intro z
  obtain ⟨d, hd, hle, hfin⟩ := hloc (b.j.base z) (Set.mem_range_self z)
  refine ⟨b.j.base ⁻¹' d.U, d.U.isOpen.preimage (map_continuous _), hd, ?_⟩
  intro p hp hpr a _ ha
  have hle' : a.U ≤ d.U := by
    change Set.range a.j.base ⊆ _
    rw [ha]
    exact Set.image_subset_iff.mpr hpr
  have ⟨u, _, hu, _⟩ := hfin
  have e : domain b.S.plus p = (opens b.S.plus p : Set (spa b.S.plus)) :=
    Set.ext fun x ↦ (mem_opens _ _ _).symm
  rw [e] at hpr ha
  obtain ⟨v, hv⟩ := rational_inside f u b d hu hle _ (spaBasicOpen_mem_spaRationalOpens hp)
    (Set.image_subset_iff.mpr hpr)
  exact hfin.shrink hle' v (by rw [ha, hv])

/-- Over an empty target chart of an endomorphism the same empty chart
is a full preimage, and the comparison acts on a zero ring. -/
theorem FiniteOn.empty (f : Y ⟶ Y) (b : AffineOpen Y) [IsEmpty (spa b.S.plus)] :
    FiniteOn f b := by
  have : IsEmpty b.A := ‹IsEmpty (spa b.S.plus)›
  have hz : IsUnit (0 : b.B) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp b.S.plus b.S.isRingOfIntegralElements _).mpr
    intro v hv
    exact isEmptyElim (⟨v, hv⟩ : spa b.S.plus)
  have : Subsingleton b.B := subsingleton_iff_zero_eq_one.mp (isUnit_zero_iff.mp hz)
  have hr : Set.range b.j.base = ∅ := Set.range_eq_empty _
  have he : Set.range (b.j ≫ f).base ⊆ Set.range b.j.base := by
    rw [Set.range_eq_empty (b.j ≫ f).base]
    exact Set.empty_subset _
  let g := IsOpenImmersion.lift b.j (b.j ≫ f) he
  have hg : b.pull b g = Pair.Hom.id b.S := Pair.Hom.ext
    (RingHom.ext fun _ ↦ Subsingleton.elim _ _)
  exact ⟨b, g, by rw [hr, Set.preimage_empty], IsOpenImmersion.lift_fac _ _ _,
    hg.symm ▸ Pair.Hom.isFinite_id b.S⟩

/-- Binary descent for an endomorphism, including empty charts. -/
theorem FiniteOn.endomorphism (f : Y ⟶ Y) (b : AffineOpen Y)
    [IsStronglyNoetherian b.B]
    (h : ∀ (a : AffineOpen Y) [IsStronglyNoetherian a.B] (x : a.B),
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x ≤ 1} →
        FiniteOn f d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | 1 ≤ z.val.valuation x} →
        FiniteOn f d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x = 1} →
        FiniteOn f d) → FiniteOn f a)
    (hloc : ∀ y ∈ b.U, ∃ d : AffineOpen Y, y ∈ d.U ∧ d.U ≤ b.U ∧ FiniteOn f d) :
    FiniteOn f b := by
  cases isEmpty_or_nonempty (spa b.S.plus) with
  | inl _ => exact FiniteOn.empty f b
  | inr _ => exact FiniteOn.of_basis f b h hloc

end ScottishTwentyFive.Eventual.Rigid
end
