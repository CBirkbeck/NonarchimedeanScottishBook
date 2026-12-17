module

public import LocalPerfectoid.Questions.Q16.ProCriteria
public import Mathlib.CategoryTheory.Limits.Connected

/-! # Open immersions and pro-étale presentations -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.AdicSpace CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {X Y : Aff p}

theorem presented_open (u : X ⟶ Y) [PreAdicSpace.IsOpenImmersion ((Perf.forget p).map u).hom] :
    PresentedEtale u := by
  let I := (Finset ℕ)ᵒᵖ
  have h := IsAnalytic.ofPair Y.integral Y.sheafy
  refine ⟨(CategoryTheory.Functor.const I).obj X, constCone I X, Iso.refl _, fun _ ↦ u,
    ⟨isLimitConstCone I X⟩, fun _ ↦ IsEtaleLocalDescription.of_isOpenImmersion _ h, ?_, ?_⟩
  · exact fun _ ↦ Category.id_comp _
  · exact fun _ ↦ rfl

theorem self_pro_relation (X : Aff p) :
    ProRelation (𝟙 (vRep p X)) (𝟙 (vRep p X)) := by
  refine ⟨X.space, 𝟙 _, 𝟙 _, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro z
    have h : PreAdicSpace.IsOpenImmersion ((Perf.forget p).map (𝟙 X)).hom := by
      rw [(Perf.forget p).map_id]; infer_instance
    refine ⟨X, 𝟙 _, inferInstance, ⟨z, rfl⟩, ?_⟩
    erw [Category.id_comp]
    exact ⟨presented_open (𝟙 X), presented_open (𝟙 X)⟩
  · intro W a b h
    rw [Category.comp_id, Category.comp_id] at h
    obtain rfl := vMap_injective h
    refine ⟨(Perf.forget p).map a, ⟨Category.comp_id _, Category.comp_id _⟩, ?_⟩
    exact fun g hg ↦ (Category.comp_id g).symm.trans hg.1

theorem pro_affinoid (X : Aff p) : ProPresentation (vRep p X) := by
  refine ⟨Unit, fun _ ↦ X, fun _ ↦ 𝟙 _, ?_, fun _ _ ↦ self_pro_relation X⟩
  have h := of_sections (A := fun _ : Unit ↦ X) (fun _ ↦ 𝟙 (rep X))
    (fun _ x ↦ ⟨(), x.down, rfl⟩)
  simp only [CategoryTheory.Functor.map_id] at h
  exact h

theorem space_point_eq {Z : AdicSpace.{0}} (a b : X.space ⟶ Z)
    (h : (space p).map a = (space p).map b) (x : X.space.obj) :
    a.hom.base x = b.hom.base x := by
  let P := (tests p).obj Z
  let F : rep X ⟶ P := (tests p).map a
  let G : rep X ⟶ P := (tests p).map b
  have e : (toSheafify (vTopology p) P).app (op X) ⟨a⟩ =
      (toSheafify (vTopology p) P).app (op X) ⟨b⟩ := by
    have he : vMap p (𝟙 X) ≫ (sheaf (vTopology p)).map (X := rep X) F =
        vMap p (𝟙 X) ≫ (sheaf (vTopology p)).map (X := rep X) G := by
      exact congrArg (vMap p (𝟙 X) ≫ ·) h
    have he' := congrArg value he
    rw [value_map, value_map] at he'
    change (toSheafify (vTopology p) P).app (op X) ⟨𝟙 _ ≫ a⟩ =
      (toSheafify (vTopology p) P).app (op X) ⟨𝟙 _ ≫ b⟩ at he'
    erw [Category.id_comp, Category.id_comp] at he'
    exact he'
  obtain ⟨I, _, W, f, hf, hc⟩ := Site.finite_of_mem (underlying p)
    (Presheaf.equalizerSieve_mem (vTopology p) (toSheafify (vTopology p) P) _ _ e)
  obtain ⟨i, y, rfl⟩ := hc x
  have h' : (Perf.forget p).map (f i) ≫ a = (Perf.forget p).map (f i) ≫ b :=
    congrArg ULift.down (hf i)
  exact congrArg (fun g ↦ g.hom.base y) h'

theorem space_eq_in_open {Z : AdicSpace.{0}} (i : Y.space ⟶ Z)
    [PreAdicSpace.IsOpenImmersion i.hom] (a : X ⟶ Y) (b : X.space ⟶ Z)
    (h : (space p).map ((Perf.forget p).map a ≫ i) = (space p).map b) :
    (Perf.forget p).map a ≫ i = b := by
  have hs : range b.hom.base ⊆ range i.hom.base := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, space_point_eq _ _ h x⟩
  obtain ⟨c, rfl⟩ := (exists_comp_eq_iff_of_isOpenImmersion i b).mpr hs
  let d : X ⟶ Y := c
  have hm : Mono ((space p).map i) := by
    change Mono ((Site.sheaf (vTopology p)).map ((tests p).map i))
    exact (Site.sheaf (vTopology p)).map_mono _
  have e : vMap p a = vMap p d := by
    apply (cancel_mono ((space p).map i)).mp
    exact ((space p).map_comp _ _).symm.trans (h.trans ((space p).map_comp c i))
  exact congrArg (fun z : X ⟶ Y ↦ (Perf.forget p).map z ≫ i) (vMap_injective e)

end ScottishSixteen.Support.Perf
end
