module
public import LocalPerfectoid.Questions.Q25.PerfectPeriodic

/-! # Finite-level analytic sections over nonaffinoid adic spaces -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

/-- Sections induced from arbitrary opens of X containing the image of g. -/
def imageSections (g : Z ⟶ X) : Set (SpaceSections Z) :=
  {s | ∃ (V : Opens X) (h : ⊤ ≤ (Opens.map g.base).obj V),
    s ∈ Set.range (g.c.app (op V) ≫ Z.toPresheafedSpace.presheaf.map (homOfLE h).op).hom.val}

theorem imageSections_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    imageSections (g ≫ f) ⊆ imageSections g := by
  rintro _ ⟨V, h, a, rfl⟩
  refine ⟨(Opens.map f.base).obj V, h, (f.c.app (op V)).hom.val a, ?_⟩
  rfl

variable {F : X ⟶ X} (T : PathCone F Y)

def PathCone.images (w : Z ⟶ Y) : Set (SpaceSections Z) :=
  ⋃ n, imageSections (w ≫ T.level n)

/-- The stage maps in the ambient system factor through the restricted
return system, including those of index not divisible by the period. -/
theorem image_return {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (r : ReturnChart F K) (w : Z ⟶ r.space T) :
    T.images (w ≫ Y.ofRestrict (T.above r.j).isOpenEmbedding) ⊆ (r.cone T).images w := by
  apply Set.iUnion_subset
  intro i
  apply Set.subset_iUnion_of_subset i
  let k := r.m * i - i
  have hk : i + k = r.m * i := Nat.add_sub_of_le (Nat.le_mul_of_pos_left i r.pos)
  have he : (w ≫ (r.cone T).level i) ≫ (r.j ≫ iterateMap F k) =
      (w ≫ Y.ofRestrict (T.above r.j).isOpenEmbedding) ≫ T.level i := by
    rw [Category.assoc, ← Category.assoc ((r.cone T).level i), r.cone_level T i,
      Category.assoc, ← hk, T.advance, Category.assoc]
  rw [← he]
  exact imageSections_comp _ _

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [IsTateRing A] (P : PairOfDefinition A)

local notation "I" => presentationLimitPreAdicSpaceTopIso Q S.plus
  S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

private theorem top_to_coeff (b : B) :
    (eqToHom (presentationLimitPresheaf_obj Q S.plus (op ⊤))).hom.val
      ((I).inv.val b) = coeff S Q ⊤ b := by
  rw [presentationLimitPreAdicSpaceTopIso_inv]
  let G := TopCommRingCat.isCompleteSeparated.ι
  have h : eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (presentationLimitPresheaf_obj Q S.plus (op ⊤)).symm) ≫
        G.map (eqToHom (presentationLimitPresheaf_obj Q S.plus (op ⊤))) = 𝟙 _ := by
    simp only [eqToHom_map, eqToHom_trans, eqToHom_refl]
  have h' := congrArg (fun j ↦ j.val (coeff S Q ⊤ b)) h
  exact h'

include hS in
theorem chart_image (g : aff S Q hQ ⟶ chart P) (b : B)
    (hb : (I).inv.val b ∈ imageSections g) :
    let v := presentationLimitHomPairHom P Q (fullPair A) S P.le_powerBoundedSubring hQ g
    ∃ (V : Opens (Space A))
      (h : ⊤ ≤ (Opens.map (spaComapTopHom v.toRingHom v.continuous_toRingHom
        v.map_mem_plus)).obj V),
      coeff S Q ⊤ b ∈ Set.range (Local.pull S hS Q hQ P v.toRingHom v.continuous_toRingHom
        v.map_mem_plus h) := by
  let v := presentationLimitHomPairHom P Q (fullPair A) S P.le_powerBoundedSubring hQ g
  have he : presentationLimitPreAdicSpacePairComap P Q P.le_powerBoundedSubring hQ
      (hS.isSheaf Q hQ) v = g :=
    presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom _ _ _ _ _ _ _ _
  rw [← he, presentationLimitPreAdicSpacePairComap_def] at hb
  unfold imageSections at hb
  rw [presentationLimitPreAdicSpaceComap_toHom] at hb
  obtain ⟨V, h, a, ha⟩ := hb
  refine ⟨V, h, (eqToHom (presentationLimitPresheaf_obj P (powerBoundedSubring A)
      (op V))).hom.val a, ?_⟩
  rw [← top_to_coeff S Q hQ b, ← ha]
  let ψ := presentationLimitPresheafComap (P := P) (P' := Q) v.toRingHom v.continuous_toRingHom
    v.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem (hS.isSheaf Q hQ)
  have e : (ψ.app (op V) ≫ (presentationLimitPresheaf Q S.plus).map (homOfLE h).op) ≫
      eqToHom (presentationLimitPresheaf_obj Q S.plus (op ⊤)) =
      eqToHom (presentationLimitPresheaf_obj P (powerBoundedSubring A) (op V)) ≫
        presentationLimitComap (P := P) (P' := Q) v.toRingHom v.continuous_toRingHom
          v.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          (hS.isSheaf Q hQ) V ≫ presentationLimitMap h := by
    unfold ψ
    erw [presentationLimitPresheafComap_app, presentationLimitPresheaf_map Q S.plus (homOfLE h).op]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  exact congrArg (fun g ↦ g.hom.val a) e.symm

end ScottishTwentyFive.Eventual.Rigid
end
