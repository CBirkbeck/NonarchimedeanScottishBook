/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import LocalPerfectoid.Questions.Q32.NilSheafyExact
public import LocalPerfectoid.Shared.CompareChar
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Topology
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Uniform

/-!
# Sheafiness by Laurent closed embeddings

Adapted from Tau Ceti's StructurePresheaf.LaurentCover.Uniform and
StructurePresheaf.LaurentCover.StableUniform. The same argument works
for any class stable under rational localisation where completed Laurent
restriction is a closed embedding.
-/

public section
open CategoryTheory TopologicalSpace Topology TauCeti.Huber TauCeti.Huber.PairOfDefinition
open TauCeti TauCeti.ValuationSpectrum LocalPerfectoid.Sparse

namespace LocalPerfectoid.ScottishBook
attribute [local instance] Classical.decEq
universe v

abbrev AllLaurentClosed (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] : Prop :=
  ∀ (P : PairOfDefinition A) (f : A)
    (h : HasDenominatorPower P ({1} : Finset A) f (Localization.Away f)),
    LaurentClosed P f (Localization.Away (1 : A)) (Localization.Away f) h

section Top
variable {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A]
  (ha : AllLaurentClosed A) (P : PairOfDefinition A) {Aplus : Subring A}

include ha
theorem isClosedEmbedding_presentationLimitMap_laurentCoverOpen_of_closed
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (f : A) :
    IsClosedEmbedding fun x : presentationLimit (P := P) Aplus ⊤ ↦
      ((presentationLimitMap (P := P)
          (le_top : laurentCoverOpen Aplus f true ≤ ⊤)).hom.val x,
        (presentationLimitMap (P := P)
          (le_top : laurentCoverOpen Aplus f false ≤ ⊤)).hom.val x) := by
  exact isClosedEmbedding_presentationLimitMap_laurentCoverOpen_of_isClosedEmbedding_toCompletionLoc
    P hAplus f fun hden₂ ↦
      ha P f hden₂

theorem injective_presentationLimitMap_laurentCoverOpen_of_closed
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (f : A) :
    Function.Injective fun (x : presentationLimit (P := P) Aplus ⊤) (b : Bool) ↦
      (presentationLimitMap (P := P) (le_top : laurentCoverOpen Aplus f b ≤ ⊤)).hom.val x :=
  injective_presentationLimitMap_laurentCoverOpen_of_injective_toCompletionLoc P hAplus f
    fun hden₂ ↦ (ha P f hden₂).injective

theorem exists_presentationLimitMap_eq_of_laurentCoverOpen_of_closed
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (f : A)
    (x : ∀ b, presentationLimit (P := P) Aplus (laurentCoverOpen Aplus f b))
    (hx : (presentationLimitMap (P := P) (inf_le_left :
        laurentCoverOpen Aplus f true ⊓ laurentCoverOpen Aplus f false ≤ _)).hom.val (x true) =
      (presentationLimitMap (P := P) (inf_le_right :
        laurentCoverOpen Aplus f true ⊓ laurentCoverOpen Aplus f false ≤ _)).hom.val (x false)) :
    ∃ a : presentationLimit (P := P) Aplus ⊤, ∀ b,
      (presentationLimitMap (P := P) (le_top : laurentCoverOpen Aplus f b ≤ ⊤)).hom.val a =
        x b :=
  exists_presentationLimitMap_eq_of_laurentCoverOpen_of_exact_toCompletionLoc P hAplus f
    (fun hden₂ ↦ laurent_exact_of_closed P f _ _ hden₂ _ (ha P f hden₂)) x hx


end Top

section Rational

variable {C : ∀ (A : Type v) [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A], Prop}
    (step : ∀ {A : Type v} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A],
      C A → ∀ (P : PairOfDefinition A) (c : RationalChart A), C (c.model P))
    (test : ∀ {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A],
      C A → AllLaurentClosed A)
    {A : Type v} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    (ha : C A) (P : PairOfDefinition A) {Aplus : Subring A}

include step test ha
theorem isClosedEmbedding_presentationLimitMap_inf_laurentCoverOpen_of_closedOnCharts
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {W : Opens ↥(spa Aplus)}
    (hW : W ∈ spaRationalOpens Aplus) (f : A) :
    IsClosedEmbedding fun x : presentationLimit (P := P) Aplus W ↦
      ((presentationLimitMap (P := P)
          (inf_le_left : W ⊓ laurentCoverOpen Aplus f true ≤ W)).hom.val x,
        (presentationLimitMap (P := P)
          (inf_le_left : W ⊓ laurentCoverOpen Aplus f false ≤ W)).hom.val x) := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  have hden := hasDenominatorPower_of_isOpen_span P T s (Localization.Away s) hT
  let _ := locUniformSpace P T s _ hden
  have _ := isUniformAddGroup_locUniformSpace P T s _ hden
  have _ := isTopologicalRing_locUniformSpace P T s _ hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s _ hden
  have hl := test (step ha P ⟨s,T,IsTateRing.eq_top_of_isOpen hT⟩)
  exact isClosedEmbedding_presentationLimitMap_inf_laurentCoverOpen_of_locOpensComap
    P Aplus T s _ hden hAplus hT f
      (isClosedEmbedding_presentationLimitMap_laurentCoverOpen_of_closed hl
        (completionLocalization P T s _ hden)
        (isPowerBounded_of_mem_completedPlusSubring P Aplus hAplus T s _ hden)
        (toCompletionLoc P T s _ hden f))

theorem injective_presentationLimitMap_inf_laurentCoverOpen_of_closedOnCharts
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (f : A) :
    Function.Injective fun (x : presentationLimit (P := P) Aplus (spaBasicOpen Aplus T s))
        (b : Bool) ↦
      (presentationLimitMap (P := P)
        (inf_le_left : spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f b ≤ _)).hom.val x := by
  have hden := hasDenominatorPower_of_isOpen_span P T s (Localization.Away s) hT
  let _ := locUniformSpace P T s _ hden
  have _ := isUniformAddGroup_locUniformSpace P T s _ hden
  have _ := isTopologicalRing_locUniformSpace P T s _ hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s _ hden
  have hl := test (step ha P ⟨s,T,IsTateRing.eq_top_of_isOpen hT⟩)
  exact injective_presentationLimitMap_inf_laurentCoverOpen_of_locOpensComap P Aplus T s _ hden
    hAplus hT f (injective_presentationLimitMap_laurentCoverOpen_of_closed hl _
      (isPowerBounded_of_mem_completedPlusSubring P Aplus hAplus T s _ hden) _)

theorem exists_presentationLimitMap_eq_of_inf_laurentCoverOpen_of_closedOnCharts
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (f : A)
    (x : ∀ b, presentationLimit (P := P) Aplus
      (spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f b))
    (hx : (presentationLimitMap (P := P) (inf_le_left :
        (spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f true) ⊓
          (spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f false) ≤ _)).hom.val (x true) =
      (presentationLimitMap (P := P) (inf_le_right :
        (spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f true) ⊓
          (spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f false) ≤ _)).hom.val (x false)) :
    ∃ a : presentationLimit (P := P) Aplus (spaBasicOpen Aplus T s), ∀ b,
      (presentationLimitMap (P := P)
        (inf_le_left : spaBasicOpen Aplus T s ⊓ laurentCoverOpen Aplus f b ≤ _)).hom.val a =
          x b := by
  have hden := hasDenominatorPower_of_isOpen_span P T s (Localization.Away s) hT
  let _ := locUniformSpace P T s _ hden
  have _ := isUniformAddGroup_locUniformSpace P T s _ hden
  have _ := isTopologicalRing_locUniformSpace P T s _ hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s _ hden
  have hl := test (step ha P ⟨s,T,IsTateRing.eq_top_of_isOpen hT⟩)
  exact exists_presentationLimitMap_eq_of_inf_laurentCoverOpen_of_locOpensComap P Aplus T s _ hden
    hAplus hT f (exists_presentationLimitMap_eq_of_laurentCoverOpen_of_closed hl _
      (isPowerBounded_of_mem_completedPlusSubring P Aplus hAplus T s _ hden) _) x hx

theorem isSheafFor_ofArrows_inf_laurentCoverOpen_of_closedOnCharts
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {W : Opens ↥(spa Aplus)}
    (hW : W ∈ spaRationalOpens Aplus) (f : A) :
    (Presieve.ofArrows (fun b ↦ W ⊓ laurentCoverOpen Aplus f b)
      fun _ ↦ homOfLE inf_le_left).IsSheafFor
        (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
          forget _root_.TopCommRingCat) := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  exact isSheafFor_ofArrows_inf_laurentCoverOpen_of_injective P f
    (injective_presentationLimitMap_inf_laurentCoverOpen_of_closedOnCharts step test ha P hAplus hT f)
    (exists_presentationLimitMap_eq_of_inf_laurentCoverOpen_of_closedOnCharts step test ha P hAplus hT f)


omit ha in
theorem continuousGluing : ContinuousLaurentGluing C where
  completion_localization P T s hT hA := step hA P ⟨s,T,IsTateRing.eq_top_of_isOpen hT⟩
  isSheafFor_ofArrows_inf_laurentCoverOpen P _ hA hAplus _ hW f :=
    isSheafFor_ofArrows_inf_laurentCoverOpen_of_closedOnCharts step test hA P hAplus hW f
  isInducing_inf_laurentCoverOpen P _ hA hAplus _ hW f :=
    (isClosedEmbedding_presentationLimitMap_inf_laurentCoverOpen_of_closedOnCharts
      step test hA P hAplus hW f).isInducing

theorem sheafy_of_closed [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] : IsSheafyRing A :=
  isSheafyRing_iff_forall_isSheafyForEveryPresentation.mpr fun _ h =>
    ⟨h,fun Q hQ => isSheaf_presentationLimitPresheaf_of_continuousLaurentGluing Q
      (continuousGluing step test) ha hQ h.isPowerBounded_of_mem⟩

end Rational
end LocalPerfectoid.ScottishBook
