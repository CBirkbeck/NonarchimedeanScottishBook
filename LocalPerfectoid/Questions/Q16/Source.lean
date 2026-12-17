module

public import LocalPerfectoid.Questions.Q16.OpenPresentation

/-! # Pro-étale presentations for the source of the action -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.AdicSpace CategoryTheory Limits Site Set Opposite
open ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {X : Aff p}

theorem binary_cover {W : presheaf p} (a b : W ⟶ rep X) {Z : Sheaf (vTopology p) (Type 1)}
    (v : Bool → (vRep p X ⟶ Z))
    (h : IsPushout ((sheaf (vTopology p)).map a) ((sheaf (vTopology p)).map b)
      (v false) (v true)) :
    Covers (fun _ ↦ X) v := by
  let w (i : Bool) := if i then pushout.inr a b else pushout.inl a b
  have hw (Y : Aff p) (x : (pushout a b).obj (op Y)) :
      ∃ i, ∃ g : Y ⟶ X, (w i).app (op Y) ⟨g⟩ = x := by
    rcases pushout_joint ((IsPushout.of_hasPushout a b).map
        ((evaluation _ (Type 1)).obj (op Y))) x with ⟨u, hu⟩|⟨u, hu⟩
    · exact ⟨false, u.down, hu⟩
    · exact ⟨true, u.down, hu⟩
  have H := (IsPushout.of_hasPushout a b).map (sheaf (vTopology p))
  let e := H.isoIsPushout _ _ h
  have he (i : Bool) : (sheaf (vTopology p)).map (w i) ≫ e.hom = v i := by
    cases i
    · exact H.inl_isoIsPushout_hom _ _ h
    · exact H.inr_isoIsPushout_hom _ _ h
  intro Y u
  obtain ⟨I, hi, A, f, hf, hc⟩ := of_sections (A := fun _ : Bool ↦ X) w hw Y (u ≫ e.inv)
  refine ⟨I, hi, A, f, ?_, hc⟩
  intro i
  obtain ⟨j, g, hg⟩ := hf i
  refine ⟨j, g, ?_⟩
  exact (cancel_mono e.inv).mp (by rw [Category.assoc, hg, Category.assoc, ← he j,
    Category.assoc, Iso.hom_inv_id, Category.comp_id])

theorem open_relation {Z R : AdicSpace.{0}} (i j : X.space ⟶ Z)
    (hi : PreAdicSpace.IsOpenImmersion i.hom)
    (s t : R ⟶ X.space) (hs : PreAdicSpace.IsOpenImmersion s.hom)
    (ht : PreAdicSpace.IsOpenImmersion t.hom) (pb : IsPullback s t i j)
    (hR : ∀ z : R.obj, ∃ (U : Aff p) (u : U.space ⟶ R),
      PreAdicSpace.IsOpenImmersion u.hom ∧ z ∈ range u.hom.base) :
    ProRelation (A := X) (B := X) ((space p).map i) ((space p).map j) := by
  refine ⟨R, s, t, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨U, u, hu, hz⟩ := hR z
    refine ⟨U, u, hu, hz, ?_, ?_⟩
    · let f : U ⟶ X := show U.space ⟶ X.space from u ≫ s
      have : PreAdicSpace.IsOpenImmersion ((Perf.forget p).map f).hom :=
        PreAdicSpace.IsOpenImmersion.comp u.hom s.hom
      exact presented_open f
    · let f : U ⟶ X := show U.space ⟶ X.space from u ≫ t
      have : PreAdicSpace.IsOpenImmersion ((Perf.forget p).map f).hom :=
        PreAdicSpace.IsOpenImmersion.comp u.hom t.hom
      exact presented_open f
  · intro U g
    change (space p).map (g ≫ s) ≫ (space p).map i =
      (space p).map (g ≫ t) ≫ (space p).map j
    rw [← (space p).map_comp, ← (space p).map_comp, Category.assoc, pb.w, Category.assoc]
  · intro U a b h
    have h' : (Perf.forget p).map a ≫ i = (Perf.forget p).map b ≫ j := by
      apply space_eq_in_open i a
      exact ((space p).map_comp _ _).trans (h.trans ((space p).map_comp _ _).symm)
    refine ⟨pb.lift _ _ h', ⟨pb.lift_fst _ _ _, pb.lift_snd _ _ _⟩, ?_⟩
    exact fun g hg ↦ pb.hom_ext (hg.1.trans (pb.lift_fst _ _ _).symm)
      (hg.2.trans (pb.lift_snd _ _ _).symm)

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

theorem open_charts (V : Opens (chart F p T).obj) (z : ((chart F p T).restrict V).obj) :
    ∃ (U : Aff p) (u : U.space ⟶ (chart F p T).restrict V),
      PreAdicSpace.IsOpenImmersion u.hom ∧ z ∈ range u.hom.base := by
  let j := (chart F p T).ofRestrict V
  have hz : (points F p T).symm (j.hom.base z) ∈ (points F p T) ⁻¹' (V : Set _) := by
    rw [mem_preimage, Homeomorph.apply_symm_apply]
    unfold j; rw [ofRestrict_base_apply]; exact z.property
  obtain ⟨U, hu, hm, hs⟩ := exists_isClopen_mem_of_isOpen
    (V.isOpen.preimage (points F p T).continuous) hz
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu.isClosed.isCompact
  let f := ProfiniteChart.map F p (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, T))
  have : PreAdicSpace.IsOpenImmersion f.hom := open_immersion_of_clopen F p hu
  have h : range f.hom.base ⊆ range j.hom.base := by
    unfold j
    rw [range_ofRestrict]
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (points F p U).surjective x
    unfold f
    rw [map_points]
    exact hs x.property
  let u := liftOfIsOpenImmersion j f h
  have hu : PreAdicSpace.IsOpenImmersion u.hom := by unfold u j; infer_instance
  have he : u ≫ j = f := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨profinite p F U, u, hu, points F p U ⟨_, hm⟩, j.hom.isOpenEmbedding.injective ?_⟩
  change (u ≫ j).hom.base _ = _
  rw [he]
  unfold f
  rw [map_points]
  exact (points F p T).apply_symm_apply _

theorem action_pro (I : Sys) : ProPresentation ((space p).obj (actionSpace F p I)) := by
  let X := profinite p F Double
  let v (b : Bool) : vRep p X ⟶ (space p).obj (actionSpace F p I) :=
    (space p).map (sheet F p I b)
  refine ⟨Bool, fun _ ↦ X, v, ?_, ?_⟩
  · exact binary_cover (X := X) ((tests p).map (j F p I)) ((tests p).map (k F p I)) v
      (action_pushout p F I)
  · have hs (b : Bool) : PreAdicSpace.IsOpenImmersion (sheet F p I b).hom := by
      unfold sheet; infer_instance
    have h (b : Bool) : ProRelation (v b) (v b) := by
      exact open_relation (X := profinite p F Double) (sheet F p I b) (sheet F p I b) (hs b) (𝟙 _)
        (𝟙 _)
        inferInstance
        inferInstance
        (IsKernelPair.id_of_mono (sheet F p I b))
          (fun z ↦ ⟨profinite p F Double, 𝟙 _, inferInstance, z, rfl⟩)
    have hj : PreAdicSpace.IsOpenImmersion (j F p I).hom := inferInstance
    have hk : PreAdicSpace.IsOpenImmersion (k F p I).hom := inferInstance
    intro l r
    cases l <;> cases r
    · exact h _
    · exact open_relation (X := profinite p F Double) _ _ (hs false) _ _ hj hk
        (OpenGlue.pb (j F p I) (k F p I))
        (open_charts p F (overlap F p I))
    · exact open_relation (X := profinite p F Double) _ _ (hs true) _ _ hk hj
        (OpenGlue.pb (j F p I) (k F p I)).flip
        (open_charts p F (overlap F p I))
    · exact h _

end ScottishSixteen.Support.Perf
end
