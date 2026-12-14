module
public import LocalPerfectoid.Questions.Q40.AdicTowerTilde
public import Mathlib.Algebra.Category.Ring.Colimits

/-!
# The direct limit on a density chart

For the identity tower, identify the approximation subring with the
image of the universal map from the categorical colimit of commutative
rings. The indexing order records advancement in the tower and shrinking
of the factoring affinoid open.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
  LocalPerfectoid.Fibres CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

theorem colimit_image {J : Type} [SmallCategory J] {D : J ⥤ CommRingCat.{0}} (c : Cocone D) :
    (colimit.desc D c).hom.range =
      Subring.closure (⋃ j : J, (Set.range (fun x : D.obj j => (c.ι.app j).hom x) : Set c.pt)) := by
  let S := Subring.closure (⋃ j : J, (Set.range (fun x : D.obj j => (c.ι.app j).hom x) : Set c.pt))
  let d : Cocone D := {
    pt := CommRingCat.of S
    ι := {
      app := fun j => CommRingCat.ofHom ((c.ι.app j).hom.codRestrict S
        (fun x => Subring.subset_closure (Set.mem_iUnion.mpr ⟨j,x,rfl⟩)))
      naturality := by
        intro i j f
        erw [Functor.const_obj_map, Category.comp_id]
        apply CommRingCat.hom_ext
        exact RingHom.ext fun x => Subtype.ext (ConcreteCategory.congr_hom (c.w f) x)
    }
  }
  have he : colimit.desc D d ≫ CommRingCat.ofHom S.subtype = colimit.desc D c := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, colimit.ι_desc]
    rfl
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    rw [← he]
    exact (ConcreteCategory.hom (colimit.desc D d) z).property
  · apply Subring.closure_le.mpr
    apply Set.iUnion_subset
    rintro j _ ⟨z,rfl⟩
    exact ⟨(colimit.ι D j).hom z,ConcreteCategory.congr_hom (colimit.ι_desc c j) z⟩

variable {Y X : PreAdicSpace.{0}} (f : Y ⟶ X)

/-- All pairs of a level and a factoring affinoid, ordered by increasing
level and reverse inclusion of opens. -/
abbrev Index := {t : ℕ × (Opens X)ᵒᵈ //
    PreAdicSpace.isAffinoid (X.restrict (OrderDual.ofDual t.2).isOpenEmbedding) ∧
    ∀ y, f.base y ∈ OrderDual.ofDual t.2}

abbrev Index.domain {f : Y ⟶ X} (i : Index f) : Opens X := OrderDual.ofDual i.val.2

theorem smaller {i j : Index f} (a : i ⟶ j) : j.domain ≤ i.domain :=
  (show i.val ≤ j.val from leOfHom a).2

def densityDiagram : Index f ⥤ CommRingCat.{0} where
  obj i := X.toRingPresheafedSpace.presheaf.obj (op i.domain)
  map a := X.toRingPresheafedSpace.presheaf.map (homOfLE (smaller f a)).op
  map_id i := X.toRingPresheafedSpace.presheaf.map_id (op i.domain)
  map_comp a b := X.toRingPresheafedSpace.presheaf.map_comp
    (homOfLE (smaller f a)).op (homOfLE (smaller f b)).op

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    (g : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ X)

def densityCocone : Cocone (densityDiagram g) where
  pt := CommRingCat.of R
  ι := {
    app := fun i => localPull g i.domain i.property.2 ≫
      CommRingCat.ofHom (sectionsEquiv S Q hQ).toRingHom
    naturality := by
      intro i j a
      erw [Functor.const_obj_map, Category.comp_id]
      apply CommRingCat.hom_ext
      exact RingHom.ext fun s => congrArg (sectionsEquiv S Q hQ)
        (localPull_res g (smaller g a) j.property.2 i.property.2 s)
  }

theorem union_images :
    (⋃ j, Set.range ((densityCocone S Q hQ g).ι.app j).hom) = fromAffinoids S Q hQ g := by
  ext r
  constructor
  · intro h
    obtain ⟨j,s,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨j.domain,j.property.1,j.property.2,s,rfl⟩
  · rintro ⟨V,ha,hf,s,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨(0,OrderDual.toDual V),ha,hf⟩,s,rfl⟩

theorem approximation_eq_colimit_image {Z W : AdicSpace.{0}} (π : ℕ → (Z ⟶ W))
    (hc : ∀ n, π (n+1) ≫ 𝟙 W = π n)
    (i : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ Z.obj) :
    approximation π S Q hQ i =
      (colimit.desc _ (densityCocone S Q hQ (i ≫ (π 0).hom))).hom.range := by
  erw [colimit_image,union_images S Q hQ (i ≫ (π 0).hom),approximation]
  congr 1
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => by rw [projection_eq π hc n]
  · exact Set.subset_iUnion (fun n => fromAffinoids S Q hQ (i ≫ (π n).hom)) 0

end
end LocalPerfectoid.ScottishBook.Tower
