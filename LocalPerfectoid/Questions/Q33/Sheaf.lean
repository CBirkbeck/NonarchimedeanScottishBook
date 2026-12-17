module
public import LocalPerfectoid.Questions.Q33.Glue
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.KanExtension
import TauCeti.Topology.Category.TopCommRingCat.Sheaf

/-! # Topological sheafiness from retractions over rational covers

The comparison over a cover is allowed to depend on that cover, including
its chosen rational presentations.
-/

@[expose] public section
namespace ScottishThirtyThree
open CategoryTheory Opposite TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

universe u v

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {C : Type v} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {Ap : Subring A} {Cp : Subring C}

/-- It suffices to prove unique gluing and the inducing property for each rational
cover of each rational subset, with one choice of the pair of definition. -/
theorem sheafy_of_gluing (P : PairOfDefinition A) (hA : IsRingOfIntegralElements Ap)
    (h : ∀ {W : Opens (spa Ap)} {ι : Type u} {U : ι → Opens (spa Ap)},
      W ∈ spaRationalOpens Ap → (∀ i, U i ∈ spaRationalOpens Ap) →
      ∀ hU : ⨆ i, U i = W, Gluing P hU) : IsSheafyForEveryPresentation Ap := by
  refine (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr ⟨hA, ?_⟩
  refine isSheaf_presentationLimitPresheaf_of_isSheaf_rational <|
    Presheaf.isSheaf_of_isSheaf_comp _ _ TopCommRingCat.isCompleteSeparated.ι fun E ↦ ?_
  refine isSheaf_rational_comp_of_isSheafFor_ofArrows (Aplus := Ap) P
    (TopCommRingCat.isCompleteSeparated.ι ⋙ coyoneda.obj (op E)) ?_
  intro W ι U hW hV hU
  have hl := h hW hV hU
  rw [Presieve.isSheafFor_iff_generate]
  refine TauCeti.TopCommRingCat.isSheafFor_of_isSheafFor_forget
    (presentationLimitPresheaf P Ap ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (Sieve.ofArrows _ _).arrows ((Presieve.isSheafFor_iff_generate _).mp ?_)
    ((TauCeti.TopCommRingCat.isInducing_restrictionMap_ofArrows_iff _ _ _).mpr ?_) E
  · exact (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P _).mpr hl.glue
  · exact (isInducing_restrictionMap_iff_isInducing_presentationLimitMap P _).mpr hl.inducing

/-- Descent of sheafiness by coverwise retractions on the actual adic spectra. -/
theorem sheafy_of_lifts (P : PairOfDefinition A) (Q : PairOfDefinition C)
    (hA : IsRingOfIntegralElements Ap) (hC : IsSheafyForEveryPresentation Cp)
    (hlift : ∀ {W : Opens (spa Ap)} {ι : Type u} {U : ι → Opens (spa Ap)},
      W ∈ spaRationalOpens Ap → (∀ i, U i ∈ spaRationalOpens Ap) → ∀ hU : ⨆ i, U i = W,
      ∃ (Z : Opens (spa Cp)) (V : ι → Opens (spa Cp)) (hV : ⨆ i, V i = Z),
        Nonempty (CoverRetract P Q hU hV)) :
    IsSheafyForEveryPresentation Ap := by
  apply sheafy_of_gluing P hA
  intro W ι U hW hV hU
  obtain ⟨Z, V, hZ, ⟨d⟩⟩ := hlift hW hV hU
  exact d.gluing (gluing_of_sheafy Q hC hZ)

end ScottishThirtyThree
