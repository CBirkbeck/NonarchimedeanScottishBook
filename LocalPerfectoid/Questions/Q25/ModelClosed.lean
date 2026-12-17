module
public import LocalPerfectoid.Questions.Q25.ModelRational

/-! # Closed embeddings of rational sections under surjections on adic spectra -/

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

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem rational_preimage {V : Opens (spa R.plus)} (hV : V ∈ spaRationalOpens R.plus) :
    V⁻ V ∈ spaRationalOpens S.plus := by
  apply mem_spaRationalOpens.mpr
  refine spaComap_preimage_mem_spaRationalFamily θ hθ R.plus S.plus hθp ?_
    (mem_spaRationalOpens.mp hV)
  intro J hJ
  rw [(IsTateRing.isOpen_iff_eq_top _).mp hJ, Ideal.map_top]
  exact (IsTateRing.isOpen_iff_eq_top _).mpr rfl

theorem coeff_cont (U : Opens (spa S.plus)) : Continuous (coeff S Q U) :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
    (toPresentationLimit (P := Q) S.plus U).hom).property

def sectionMap (V : Opens (spa R.plus)) : LocalSections R W V →+* LocalSections S Q (V⁻ V) :=
  (presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V).hom.val

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem sectionMap_cont (V : Opens (spa R.plus)) :
    Continuous (sectionMap R S hs W Q hQ θ hθ hθp V) :=
  (presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V).hom.property

theorem sectionMap_coeff (V : Opens (spa R.plus)) (a : C) :
    sectionMap R S hs W Q hQ θ hθ hθp V (coeff R W V a) = coeff S Q (V⁻ V) (θ a) := by
  let m := presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V
  have key : eqToHom (CompleteSeparatedTopCommRingCat.of_obj C).symm ≫
      (toPresentationLimit (P := W) R.plus V ≫ m).hom =
      (⟨θ, hθ⟩ : TopCommRingCat.of C ⟶ TopCommRingCat.of B) ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
        (toPresentationLimit (P := Q) S.plus (V⁻ V)).hom := by
    unfold m
    rw [toPresentationLimit_comp_presentationLimitComap]
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (fun f ↦ f.val a) key

open scoped TauCeti.TopCommRingCat

include hW in
/-- If a map of affinoids is pointwise surjective and its base is stably
uniform, pullback on each rational open is a closed embedding. The
target ring of the original homomorphism need only be sheafy. -/
theorem sectionMap_closed [IsStablyUniform C] (hsur : Surjective F)
    {V : Opens (spa R.plus)} (hV : V ∈ spaRationalOpens R.plus) :
    IsClosedEmbedding (sectionMap R S hs W Q hQ θ hθ hθp V) := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  let V := spaBasicOpen R.plus T s
  let U := V⁻ V
  have hU := rational_preimage R S θ hθ hθp hV
  obtain ⟨D, _, _, _, _, _, L, g, hg, hD, he⟩ := rational_bounds R W hW hV
  obtain ⟨D', _, _, _, _, _, L', g', hg', -, he'⟩ := rational_bounds S Q hQ hU
  have := hD ‹IsStablyUniform C›
  let j := sectionMap R S hs W Q hQ θ hθ hθp V
  have hj := sectionMap_cont R S hs W Q hQ θ hθ hθp V
  have hj' := sectionMap_coeff R S hs W Q hQ θ hθ hθp V
  let O := g' ⁻¹' (L'.plus : Set D')
  have ho : IsOpen O := L'.isRingOfIntegralElements.isOpen.preimage hg'.continuous
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := C)
  refine closed_of_bounded j hj g hg _ (hπ.isUnit.map (coeff R W V))
    (hπ.map (show Continuous (g.comp (coeff R W V)) from hg.continuous.comp
      (coeff_cont R W V))).isTopologicallyNilpotent
    ((isUniform_iff.mp ‹IsUniform D›).subset
      (show (L.plus : Set D) ⊆ _ from fun _ ha ↦
        L.isRingOfIntegralElements.isPowerBounded_of_mem ha))
    (ho.mem_nhds (show 0 ∈ O by change g' 0 ∈ L'.plus; simp)) ?_
  intro z hz
  by_contra h
  have hcl : IsClosed (L.plus : Set D) :=
    L.plus.toAddSubgroup.isClosed_of_isOpen L.isRingOfIntegralElements.isOpen
  obtain ⟨hu, hd⟩ := fraction_dense R W T s hT
  obtain ⟨d, ⟨hd₁, hd₂⟩, n, a, ha⟩ := hd.inter_open_nonempty _
    ((ho.preimage hj).inter (hcl.isOpen_compl.preimage hg.continuous)) ⟨z, hz, h⟩
  have hb : IsUnit (coeff R W V (s ^ n)) := by rw [map_pow]; exact hu.pow n
  have hf : d * coeff R W V (s ^ n) = coeff R W V a := by rw [map_pow]; exact ha
  apply hd₂
  apply (he d a (s ^ n) hb hf).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := hsur x
  have hb' : IsUnit (coeff S Q U (θ (s ^ n))) := by rw [← hj']; exact hb.map j
  have hf' : j d * coeff S Q U (θ (s ^ n)) = coeff S Q U (θ a) := by
    rw [← hj', ← hj', ← map_mul, hf]
  have hi := (he' (j d) (θ a) (θ (s ^ n)) hb' hf').mp hd₁ y hx
  rw [show (F y).val = ValuationSpectrum.comap θ y.val from spaComap_val θ hθ R.plus S.plus hθp y]
  rw [valuation_le_iff, comap_vle, ← valuation_le_iff]
  exact hi

end ScottishTwentyFive.Eventual.Model
end
