module

public import LocalPerfectoid.Questions.Q21.SheafyTower
public import LocalPerfectoid.Questions.Q21.Sheafification
public import LocalPerfectoid.Questions.Q26.Challenge
public import LocalPerfectoid.Questions.Q39.GlobalSections

/-! # The adic spectrum has no perfectoid chart at the branch point -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ScottishThirtyNine.Charts.Global ScottishBook.Question26
open scoped Classical

/-- Forget the topology after taking global sections. -/
def sections : PreAdicSpace.{0}ᵒᵖ ⥤ CommRingCat.{0} :=
  PreAdicSpace.forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
    TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat

theorem top_restrict (X : PreAdicSpace.{0}) (U : Opens X) :
    sections.obj (op (X.restrict (Opens.isOpenEmbedding U))) =
      X.toRingPresheafedSpace.presheaf.obj (op U) := by
  have h : (Opens.isOpenEmbedding U).functor.obj ⊤ = U := by
    ext x
    change x ∈ U.inclusion' '' (Set.univ : Set U) ↔ _
    exact ⟨fun ⟨y, _, he⟩ ↦ he ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
  change (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).obj
    ((X.restrict (Opens.isOpenEmbedding U)).toPresheafedSpace.presheaf.obj (op ⊤)) = _
  rw [PreAdicSpace.restrict_toPresheafedSpace, PresheafedSpace.restrict_presheaf]
  change X.toRingPresheafedSpace.presheaf.obj (op ((Opens.isOpenEmbedding U).functor.obj ⊤)) = _
  rw [h]

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]

abbrev spectrum (P : PairOfDefinition R) :=
  presentationLimitPreAdicSpace P (powerBoundedSubring R)
    (isRingOfIntegralElements_powerBoundedSubring R).isPowerBounded_of_mem P.le_powerBoundedSubring

theorem no_chart (p : ℕ) [hp : Fact p.Prime] [CharP R p] (P : PairOfDefinition R)
    (x : spa (powerBoundedSubring R))
    (hm : MissingRoot (presentationLimitPresheafInCommRingCat P (powerBoundedSubring R)) x p)
    (U : Opens (spectrum P)) (hx : x ∈ U) (q : ℕ) [Fact q.Prime] :
    U ∉ (spectrum P).propOpens (IsPerfectoidAffinoid q) := by
  intro hu
  obtain ⟨B, _, _, _, _, _, _, _, _, S, _, Q, hQ, ⟨e⟩⟩ := (PreAdicSpace.mem_propOpens_iff _).mp hu
  let F := presentationLimitPresheafInCommRingCat P (powerBoundedSubring R)
  let f : R →+* F.obj (op U) := (globalMap P (powerBoundedSubring R) ≫
    F.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have := global_iso Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
  let i : CommRingCat.of B ≅ F.obj (op U) := asIso (globalMap Q S.plus) ≪≫
    sections.mapIso e.op ≪≫ eqToIso (top_restrict (spectrum P) U)
  exact hm.no_model U hx f B q ⟨i.commRingCatIsoToRingEquiv⟩

theorem no_space (p : ℕ) [hp : Fact p.Prime] [CharP R p] (P : PairOfDefinition R)
    (x : spa (powerBoundedSubring R))
    (hm : MissingRoot (presentationLimitPresheafInCommRingCat P (powerBoundedSubring R)) x p)
    (q : ℕ) : ¬ IsPerfectoidSpace q (spectrum P) := by
  rintro ⟨hq, _, h⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨U, hu, hx⟩ := h x
  exact no_chart p P x hm U hx q hu

end ScottishTwentyOne
end
