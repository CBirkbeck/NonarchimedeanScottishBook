module
public import LocalPerfectoid.Questions.Q33.Retract
import TauCeti.Topology.Category.TopCommRingCat.Sheaf

/-! # Descent of gluing and of the topology on sections

The sheaf condition in complete separated topological rings requires both
unique gluing and the induced topology for the cover. Both pass through
a split comparison without an open mapping theorem on the base.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Topology

variable {A C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
  {Ap : Subring A} {Cp : Subring C} {ι : Type*}
  {W : Opens (spa Ap)} {U : ι → Opens (spa Ap)} {Z : Opens (spa Cp)} {V : ι → Opens (spa Cp)}

/-- Elementwise gluing and the product-induced topology for one cover. -/
structure Gluing (P : PairOfDefinition A) (hU : ⨆ i, U i = W) : Prop where
  glue (x : ∀ i, Sections P (U i)) (h : ∀ i j, Agree P (x i) (x j)) :
    ∃! a : Sections P W, ∀ i, res P ((le_iSup U i).trans_eq hU) a = x i
  inducing : IsInducing (fun (a : Sections P W) i ↦ res P ((le_iSup U i).trans_eq hU) a)

/-- Glue upstairs, then apply the retraction. Uniqueness follows by pushing
a second solution upstairs. The forward map on the whole open is inducing
because its retraction is continuous. -/
theorem CoverRetract.gluing {P : PairOfDefinition A} {Q : PairOfDefinition C}
    {hU : ⨆ i, U i = W} {hV : ⨆ i, V i = Z} (d : CoverRetract P Q hU hV)
    (h : Gluing Q hV) : Gluing P hU := by
  constructor
  · intro x hx
    obtain ⟨b, hb, hu⟩ := h.glue (fun i ↦ (d.piece i).push (x i))
      (fun i j ↦ d.compat i j _ _ (hx i j))
    refine ⟨d.main.pull b, fun i ↦ ?_, fun a ha ↦ ?_⟩
    · rw [d.pull_res, hb, (d.piece i).split]
    · have he : d.main.push a = b := hu _ fun i ↦ by rw [d.push_res, ha]
      rw [← he, d.main.split]
  · have hm : IsInducing d.main.push := .of_comp d.main.cpush d.main.cpull
      (by rw [d.main.split.id]; exact .id)
    let f (x : ∀ i, Sections P (U i)) := fun i ↦ (d.piece i).push (x i)
    have hf : Continuous f :=
      continuous_pi fun i ↦ (d.piece i).cpush.comp (continuous_apply i)
    refine .of_comp (continuous_pi fun i ↦ (presentationLimitMap (P := P)
      ((le_iSup U i).trans_eq hU)).hom.property) hf ?_
    convert h.inducing.comp hm using 1
    funext a i
    exact (d.push_res i a).symm

/-- Any cover of a sheafy pair has both gluing properties, for an arbitrary
pair of definition, even one not contained in the chosen plus ring. -/
theorem gluing_of_sheafy [IsHuberRing A] (P : PairOfDefinition A)
    (h : IsSheafyForEveryPresentation Ap)
    (hU : ⨆ i, U i = W) : Gluing P hU := by
  let F := presentationLimitPresheaf P Ap ⋙ TopCommRingCat.isCompleteSeparated.ι
  have hf : Presheaf.IsSheaf (Opens.grothendieckTopology _) F :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _
      (((isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mp h).2)
  let k (i : ι) := (le_iSup U i).trans_eq hU
  let R := Presieve.ofArrows U fun i ↦ homOfLE (k i)
  have hcov : Sieve.generate R ∈ Opens.grothendieckTopology (spa Ap) W := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hU.symm ▸ hx)
    exact ⟨U i, homOfLE (k i), Sieve.ofArrows_mk _ _ i, hi⟩
  constructor
  · have h₀ := (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _root_.TopCommRingCat) hf)
    exact (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P k).mp
      (h₀.isSheafFor R hcov)
  · apply (isInducing_restrictionMap_iff_isInducing_presentationLimitMap P k).mp
    apply (TauCeti.TopCommRingCat.isInducing_restrictionMap_ofArrows_iff F U
      (fun i ↦ homOfLE (k i))).mp
    apply TauCeti.TopCommRingCat.isInducing_restrictionMap_of_isSheafFor
    intro E
    exact hf E _ hcov

end ScottishThirtyThree
end
