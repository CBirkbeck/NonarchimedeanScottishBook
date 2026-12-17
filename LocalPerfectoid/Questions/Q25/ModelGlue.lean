module
public import LocalPerfectoid.Questions.Q25.ModelClosed
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor

/-! # Lifting a scalar globally by closed embeddings on a rational cover -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (θ : C →+* B) (hθ : Continuous θ) (hθp : ∀ a ∈ R.plus, θ a ∈ S.plus)

local notation "F" => spaComapTopHom θ hθ hθp
local notation "V⁻" => Functor.obj (Opens.map F)

theorem restrict_coeff {U V : Opens (spa S.plus)} (h : U ≤ V) (b : B) :
    (presentationLimitMap (P := Q) h).hom.val (coeff S Q V b) = coeff S Q U b := by
  have eq := congrArg (fun f ↦ eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫ f.hom)
    (toPresentationLimit_comp_presentationLimitMap (P := Q) S.plus h)
  exact congrArg (fun f ↦ f.val b) eq

theorem coeff_bijective : Bijective (coeff S Q ⊤) := by
  have := isIso_toPresentationLimit_top
    (P := Q) S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
  exact (ConcreteCategory.bijective_of_isIso (toPresentationLimit (P := Q) S.plus ⊤)).comp
    (ConcreteCategory.bijective_of_isIso (eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm))

include hs hQ in
theorem glue {I : Type} (U : I → Opens (spa S.plus)) (hc : ∀ x, ∃ i, x ∈ U i)
    (s : ∀ i, LocalSections S Q (U i))
    (h : ∀ i j, (presentationLimitMap (P := Q) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val (s i) =
      (presentationLimitMap (P := Q) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val (s j)) :
    ∃! b : B, ∀ i, coeff S Q (U i) b = s i := by
  have ht := Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf Q S.plus) (TopCommRingCat.isCompleteSeparated.ι ⋙
      forget _root_.TopCommRingCat) (hs.isSheaf Q hQ)
  have h₀ := (isSheaf_iff_isSheaf_of_type _ _).mp ht
  have h₁ : (Presieve.ofArrows U fun i ↦ homOfLE (le_top : U i ≤ ⊤)).IsSheafFor
      (presentationLimitPresheaf Q S.plus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) := by
    apply h₀.isSheafFor
    intro x _
    obtain ⟨i, hi⟩ := hc x
    exact ⟨U i, homOfLE le_top, Sieve.ofArrows_mk _ _ i, hi⟩
  obtain ⟨a, ha, hu⟩ := (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap Q _).mp h₁ s h
  obtain ⟨b, rfl⟩ := (coeff_bijective S Q).2 a
  refine ⟨b, fun i ↦ ?_, fun c h' ↦ (coeff_bijective S Q).1 (hu _ fun i ↦ ?_)⟩
  · exact (restrict_coeff S Q le_top b).symm.trans (ha i)
  · exact (restrict_coeff S Q le_top c).trans (h' i)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem restrict_sectionMap {V V' : Opens (spa R.plus)} (h : V' ≤ V) (s : LocalSections R W V)
    (h' : V⁻ V' ≤ V⁻ V) :
    sectionMap R S hs W Q hQ θ hθ hθp V' ((presentationLimitMap h).hom.val s) =
      (presentationLimitMap h').hom.val (sectionMap R S hs W Q hQ θ hθ hθp V s) :=
  congrArg (fun f ↦ f.hom.val s) (presentationLimitMap_comp_presentationLimitComap
    (P := W) θ hθ hθp S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) h)

include hW in
/-- Section lifts on a rational cover of the source glue uniquely whenever
the map is surjective on points. -/
theorem global_lift [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (hsur : Surjective F) (b : B) (hl : ∀ x : spa R.plus, ∃ V ∈ spaRationalOpens R.plus,
      x ∈ V ∧ coeff S Q (V⁻ V) b ∈ Set.range (sectionMap R S hs W Q hQ θ hθ hθp V)) :
    b ∈ Set.range θ := by
  choose V hV hx s h using hl
  have hh (i j : spa R.plus) :
      (presentationLimitMap (P := W) (inf_le_left : V i ⊓ V j ≤ V i)).hom.val (s i) =
      (presentationLimitMap (P := W) (inf_le_right : V i ⊓ V j ≤ V j)).hom.val (s j) := by
    apply (sectionMap_closed R S hs W hW Q hQ θ hθ hθp hsur
      (inf_mem_spaRationalOpens (hV i) (hV j))).injective
    have hi : V⁻ (V i ⊓ V j) ≤ V⁻ (V i) := fun _ hu ↦ hu.1
    have hj : V⁻ (V i ⊓ V j) ≤ V⁻ (V j) := fun _ hu ↦ hu.2
    rw [restrict_sectionMap R S hs W Q hQ θ hθ hθp inf_le_left (s i) hi,
      restrict_sectionMap R S hs W Q hQ θ hθ hθp inf_le_right (s j) hj, h, h,
      restrict_coeff, restrict_coeff]
  obtain ⟨c, hc, -⟩ := glue R hr W hW V (fun i ↦ ⟨i, hx i⟩) s hh
  refine ⟨c, ?_⟩
  let U := fun i ↦ V⁻ (V i)
  obtain ⟨_, _, hu⟩ := glue S hs Q hQ U (fun y ↦ ⟨F y, hx (F y)⟩)
    (fun i ↦ coeff S Q (U i) b) (by intro i j; rw [restrict_coeff, restrict_coeff])
  refine (hu _ ?_).trans (hu b (fun _ ↦ rfl)).symm
  intro i
  unfold U
  rw [← sectionMap_coeff R S hs W Q hQ θ hθ hθp, hc, h]

end ScottishTwentyFive.Eventual.Model
end
