module
public import LocalPerfectoid.Questions.Q25.UniformCone

/-! # Density on a perfectoid cover of the ambient limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

open AlgebraicGeometry.PresheafedSpace.IsOpenImmersion in
theorem imageSections_of_open (g : Z ⟶ Y) (f : Y ⟶ X) [IsOpenImmersion f]
    (a : SpaceSections Y) : g.appTop a ∈ imageSections (g ≫ f) := by
  let V := (opensFunctor f.toHom).obj ⊤
  have h : ⊤ ≤ (Opens.map (g ≫ f).base).obj V := by
    intro z _
    exact ⟨g.base z, trivial, rfl⟩
  have he : invApp f.toHom ⊤ ≫ (g ≫ f).c.app (op V) ≫
      Z.toPresheafedSpace.presheaf.map (homOfLE h).op = g.c.app (op ⊤) := by
    unfold V
    erw [comp_c_app, ← Category.assoc, ← Category.assoc, invApp_app,
      g.c.naturality, Category.assoc, TopCat.Presheaf.pushforward_obj_map,
      ← Functor.map_comp]
    have id : ∀ (k : op (⊤ : Opens Z) ⟶ op (⊤ : Opens Z)), k = 𝟙 _ :=
      fun _ ↦ Subsingleton.elim _ _
    have hId (k : op (⊤ : Opens Z) ⟶ op (⊤ : Opens Z)) :
        Z.toPresheafedSpace.presheaf.map k = 𝟙 _ := by
      rw [id k, CategoryTheory.Functor.map_id]
    erw [hId, Category.comp_id]
  refine ⟨V, h, (invApp f.toHom ⊤).hom.val a, ?_⟩
  rw [PreAdicSpace.Hom.appTop_def]
  exact congrArg (fun u ↦ u.hom.val a) he

theorem appTop_map (g : Z ⟶ Y) (f : Y ⟶ X) {s : SpaceSections Y}
    (hs : s ∈ imageSections f) : g.appTop s ∈ imageSections (g ≫ f) := by
  obtain ⟨V, h, a, rfl⟩ := hs
  have h' : ⊤ ≤ (Opens.map (g ≫ f).base).obj V := fun z _ ↦ h (show g.base z ∈ ⊤ from trivial)
  have he : (f.c.app (op V) ≫ Y.toPresheafedSpace.presheaf.map (homOfLE h).op) ≫
      g.c.app (op ⊤) = (g ≫ f).c.app (op V) ≫ Z.toPresheafedSpace.presheaf.map
        (homOfLE h').op := by
    erw [Category.assoc, g.c.naturality (homOfLE h).op, ← Category.assoc]
  refine ⟨V, h', a, ?_⟩
  rw [PreAdicSpace.Hom.appTop_def]
  exact congrArg (fun u ↦ u.hom.val a) he.symm

variable {F : X ⟶ X} (T : PathCone F Y)
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (r : ReturnChart F K) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

theorem dense_ambient_sections (hY : isSheafy Y) (ha : r.approx T) (ht : r.test p) :
    Dense (T.images (Y.ofRestrict (T.above r.j).isOpenEmbedding)) := by
  apply (r.affinoid T p hY ha ht).2.mono
  intro s hs
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hs
  refine Set.mem_iUnion.mpr ⟨r.m * i, ?_⟩
  rw [← r.cone_level T i, scalars, presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply]
  exact imageSections_of_open _ _ _

/-- A cover by sheafy perfectoid affinoids whose finite-level pullbacks
from opens of X are dense in their analytic sections. -/
def PerfectCover : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsPerfectoidTateRing p B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Dense (T.images w)

theorem dense_comap_iso {W : PreAdicSpace.{0}} (k : Z ⟶ Y) (i : W ≅ Z) (h : Dense (T.images k)) :
    Dense (T.images (i.hom ≫ k)) := by
  intro z
  have he : i.hom.appTop (i.inv.appTop z) = z := by
    rw [← RingHom.comp_apply, ← PreAdicSpace.Hom.appTop_comp, i.hom_inv_id,
      PreAdicSpace.Hom.appTop_id, RingHom.id_apply]
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage i.hom.continuous_appTop) (h _)
  intro b hb
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
  apply subset_closure
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [Category.assoc]
  exact appTop_map _ _ hn

variable {I : Type*} (R : I → ReturnChart F K)

theorem perfect_cover (hY : isSheafy Y) (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base)
    (ha : ∀ i, (R i).approx T) (ht : ∀ i, (R i).test p) :
    PerfectCover T p := by
  intro y
  obtain ⟨i, hi⟩ := hR ((T.level 0).base y)
  obtain ⟨B, _, _, _, _, _, _, _, hB, S, hS, Q, hQ, ⟨φ⟩⟩ := ((R i).affinoid T p hY (ha i) (ht i)).1
  let U := T.above (R i).j
  let k := Y.ofRestrict U.isOpenEmbedding
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hB, S, hS, Q, hQ, φ.inv ≫ k, inferInstance, ?_, ?_⟩
  · let z : (R i).space T := ⟨y, hi⟩
    exact ⟨φ.hom.base z, congrArg (fun u ↦ k.base (u.base z)) φ.hom_inv_id⟩
  · exact dense_comap_iso T k φ.symm (dense_ambient_sections T (R i) p hY (ha i) (ht i))

end ScottishTwentyFive.Eventual.Rigid
end
