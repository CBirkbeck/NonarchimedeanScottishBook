module
public import LocalPerfectoid.Questions.Q18.Varying

/-! # Normal epimorphisms of small abelian sheaves are locally surjective -/


@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}


open CategoryTheory.Limits

variable {L K : AbSheaf (S := S)}

namespace Quot
variable (f : L ⟶ K)

set_option maxHeartbeats 1200000 in
/-- The kernel of the large quotient map is a small-valued sheaf:
it embeds sectionwise in the enlarged target. -/
theorem small_kernel : (enlarge S).essImage (Limits.kernel (bigMap f)) := by
  let M := Limits.kernel (bigMap f)
  have hv (X : (Etale S)ᵒᵖ) : up.essImage (M.obj.obj X) := by
    let G := M.obj.obj X
    have hinj := (AddCommGrpCat.mono_iff_injective
      ((Limits.kernel.ι (bigMap f)).hom.app X)).mp inferInstance
    have h : Function.Injective (fun z : G ↦
        ((Limits.kernel.ι (bigMap f)).hom.app X z).down) :=
      fun _ _ he ↦ hinj (ULift.ext he)
    have : _root_.Small.{0} G := small_of_injective h
    refine ⟨AddCommGrpCat.of (Shrink.{0} G),⟨AddEquiv.toAddCommGrpIso ?_⟩⟩
    exact AddEquiv.ulift.trans Shrink.addEquiv
  let P := Functor.essImage.liftFunctor M.obj up hv
  let e : P ⋙ up ≅ M.obj := Functor.essImage.liftFunctorCompIso _ _ hv
  have hp : Presheaf.IsSheaf (etaleSite S) P :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ up
      ((Presheaf.isSheaf_of_iso_iff e).mpr M.property)
  exact ⟨⟨P,hp⟩,⟨ObjectProperty.isoMk _ e⟩⟩

set_option maxHeartbeats 1500000 in
theorem factor_kernel :
    ∃ (D : AbSheaf (S := S)) (i : D ⟶ K) (_ : Mono i) (a : L ⟶ D),
      a ≫ i = f ∧ (enlarge S).map i ≫ bigMap f = 0 := by
  obtain ⟨D,⟨e⟩⟩ := small_kernel f
  let F := enlarge S
  have hz : F.map f ≫ bigMap f = 0 := by
    apply Sheaf.hom_ext
    ext U x
    exact kill f (U := U.unop) x.down
  let m := e.hom ≫ Limits.kernel.ι (bigMap f)
  let i := F.preimage m
  have hi : F.map i = m := F.map_preimage _
  have hm : Mono (F.map i) := by rw [hi]; unfold m; infer_instance
  let b := Limits.kernel.lift (bigMap f) (F.map f) hz ≫ e.inv
  let a := F.preimage b
  have ha : F.map a = b := F.map_preimage _
  refine ⟨D,i,F.mono_of_mono_map hm,a,?_,?_⟩
  · apply F.map_injective
    rw [Functor.map_comp,ha,hi]
    unfold b m
    rw [Category.assoc,Iso.inv_hom_id_assoc,Limits.kernel.lift_ι]
  · change F.map i ≫ _ = _
    rw [hi]
    unfold m
    rw [Category.assoc,Limits.kernel.condition,comp_zero]

theorem cokernel_surjective {G : AbSheaf (S := S)} {l : G ⟶ L} {h : l ≫ f = 0}
    (hc : IsColimit (CokernelCofork.ofπ f h)) : Sheaf.IsLocallySurjective f := by
  obtain ⟨D,i,hi,a,ha,ha'⟩ := factor_kernel f
  have He : l ≫ a = 0 := (cancel_mono i).mp (by rw [Category.assoc,ha,h,zero_comp])
  let b : K ⟶ D := hc.desc (CokernelCofork.ofπ a He)
  have hb : f ≫ b = a := Cofork.IsColimit.π_desc hc
  have : Epi f := Cofork.IsColimit.epi hc
  have hr : b ≫ i = 𝟙 _ := (cancel_epi f).mp (by rw [← Category.assoc,hb,ha,Category.comp_id])
  have hz : bigMap f = 0 := by
    rw [← Category.id_comp (bigMap f),← (enlarge S).map_id,← hr,
      Functor.map_comp,Category.assoc,ha',comp_zero]
  constructor
  intro U z
  apply kernel f z
  change (bigMap f).hom.app (op U) (ULift.up z) = 0
  rw [hz]
  rfl

end Quot
end ScottishEighteen.Affinoid.Site
end
