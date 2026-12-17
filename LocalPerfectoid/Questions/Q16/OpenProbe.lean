module

public import LocalPerfectoid.Questions.Q16.DoubleSheaf

/-! # Clopen profinite inclusions are actual open immersions -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.ProfiniteChart

open TauCeti TauCeti.AdicSpace CategoryTheory TopologicalSpace
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

theorem fix_clopen {Y : AdicSpace.{0}} (f : Y ⟶ chart F p T) {U : Set T} (hu : IsClopen U)
    (r : C(T, T)) (hr : ∀ t ∈ U, r t = t)
    (hf : ∀ x, (points F p T).symm (f.hom.base x) ∈ U) :
    f ≫ ProfiniteChart.map F p r = f := by
  apply ObjectProperty.hom_ext
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion
    (PreAdicSpace.isAdic_iff.mp Y.property).1
  intro y
  obtain ⟨W, hw, _, ha⟩ := around Y y Set.univ Filter.univ_mem
  refine ⟨_, (Y.ofRestrict W).hom, inferInstance, ?_, ?_⟩
  · rw [range_ofRestrict]
    exact hw
  · exact congrArg (fun z ↦ z.hom) (show Y.ofRestrict W ≫ f ≫ ProfiniteChart.map F p r =
      Y.ofRestrict W ≫ f by
        rw [← Category.assoc]
        exact fix_affine F p ha _ hu r hr fun x ↦ hf ((Y.ofRestrict W).hom.base x))

theorem open_immersion_of_clopen {U : Set T} (hu : IsClopen U) [CompactSpace U] :
    PreAdicSpace.IsOpenImmersion (ProfiniteChart.map F p
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, T))).hom := by
  let X := chart F p T
  let Y := chart F p U
  let i : C(U, T) := ⟨Subtype.val, continuous_subtypeVal⟩
  let f := ProfiniteChart.map F p i
  rcases isEmpty_or_nonempty U with h | hz
  · have : IsEmpty Y.obj := ⟨fun y ↦ isEmptyElim ((points F p U).symm y)⟩
    exact isOpenImmersion_of_isEmpty f
  let z : U := Classical.choice hz
  let V : Opens X.obj := ⟨(points F p T).symm ⁻¹' U,
    hu.isOpen.preimage (points F p T).symm.continuous⟩
  have hs : Set.range f.hom.base ⊆ Set.range (X.ofRestrict V).hom.base := by
    rw [range_ofRestrict]
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (points F p U).surjective x
    change (points F p T).symm ((ProfiniteChart.map F p i).hom.base _) ∈ U
    rw [map_points, Homeomorph.symm_apply_apply]
    exact x.property
  let g : Y ⟶ X.restrict V :=
    ObjectProperty.homMk (PreAdicSpace.IsOpenImmersion.lift _ _ hs)
  have hg : g ≫ X.ofRestrict V = f :=
    ObjectProperty.hom_ext _ (PreAdicSpace.IsOpenImmersion.lift_fac _ _ hs)
  let e : C(T, T) := ⟨U.piecewise id (fun _ ↦ z.val), continuous_piecewise
    (by rw [isClopen_iff_frontier_eq_empty.mp hu]; simp)
    continuous_id.continuousOn continuous_const.continuousOn⟩
  have he (x : T) (hx : x ∈ U) : e x = x :=
    Set.piecewise_eq_of_mem U id (fun _ ↦ z.val) hx
  have hm (x : T) : e x ∈ U := by
    by_cases hx : x ∈ U
    · rwa [he x hx]
    · change U.piecewise id (fun _ ↦ z.val) x ∈ U
      simp [Set.piecewise, hx]
  let r : C(T, U) := ⟨fun x ↦ ⟨e x, hm x⟩, e.continuous.subtype_mk _⟩
  have hr : r.comp i = ContinuousMap.id U := ContinuousMap.ext fun t ↦
    Subtype.ext (he t.val t.property)
  let h : X.restrict V ⟶ Y := X.ofRestrict V ≫ ProfiniteChart.map F p r
  have h₁ : g ≫ h = 𝟙 _ := by
    unfold h
    rw [← Category.assoc, hg]
    unfold f
    rw [← map_comp, hr, map_id]
  have h₂ : h ≫ g = 𝟙 _ := by
    rw [← cancel_mono (X.ofRestrict V), Category.assoc, hg, Category.id_comp]
    unfold h f
    rw [Category.assoc, ← map_comp]
    apply fix_clopen F p _ hu _ he
    intro x
    rw [ofRestrict_base_apply]
    exact x.property
  have : IsIso g.hom := ⟨⟨h.hom, congrArg (fun z ↦ z.hom) h₁, congrArg (fun z ↦ z.hom) h₂⟩⟩
  change PreAdicSpace.IsOpenImmersion f.hom
  rw [← hg]
  exact PreAdicSpace.IsOpenImmersion.comp g.hom (X.ofRestrict V).hom

end ScottishSixteen.ProfiniteChart
end
