module

public import LocalPerfectoid.Questions.Q18.ChartSpa
public import LocalPerfectoid.Questions.Q18.Binary

/-! # Affinoid models over a rational open -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory

variable {A B C D : Chart} {Y : PreAdicSpace.{0}} {f : Y ⟶ A.X}
    {V W : Set A.Val} {l : Hom A B} {r : Hom A C}

theorem image_of_factor {Z X : PreAdicSpace.{0}} (i : X ⟶ Y) (j : Z ⟶ X)
    (U : Set Y) (h : Set.range j.base = i.base ⁻¹' U) :
    Set.range (j ≫ i).base = Set.range i.base ∩ U := by
  rw [range_comp, h, Set.image_preimage_eq_inter_range, Set.inter_comm]

theorem Open.comp (hl : Open l V) {b : Hom B C} (hb : Open b (l.spaComap ⁻¹' W))
    (hs : W ⊆ V) : Open (b.comp l) W := by
  have := hl.immersion
  have := hb.immersion
  have he : Set.range (map b).base = (map l).base ⁻¹' (A.point ⁻¹' W) := by
    rw [hb.image]
    ext y
    simp only [Set.mem_preimage, point_map]
  constructor
  · rw [map_comp]; infer_instance
  · rw [map_comp, image_of_factor (map l) (map b) _ he, hl.image]
    exact Set.inter_eq_right.mpr (Set.preimage_mono hs)

theorem finite_of_pushout {x : Hom A C} {z : Hom B D} {v : Hom C D}
    (h : IsCompletedPushout l x z v) (hx : x.IsFiniteEtale) : z.IsFiniteEtale := by
  let _ := l.toRingHom.toAlgebra
  let _ := x.toRingHom.toAlgebra
  let _ := z.toRingHom.toAlgebra
  let _ := (z.comp l).toRingHom.toAlgebra
  have : IsScalarTower A.R B.R D.R := IsScalarTower.of_algebraMap_eq' (Pair.Hom.toRingHom_comp z l)
  exact (pair_change rfl rfl rfl h hx).1

/-- An affinoid chart over a prescribed target, covering its entire preimage
in the actual adic space. -/
structure Model (f : Y ⟶ A.X) (l : Hom A B) where
  source : Chart
  x : Hom B source
  et : x.IsFiniteEtale
  i : source.X ⟶ Y
  imm : IsOpenImmersion i
  image : Set.range i.base = f.base ⁻¹' Set.range (map l).base
  comm : i ≫ f = map x ≫ map l

/-- A statement depending only on the target open. -/
def HasModel (f : Y ⟶ A.X) (V : Set A.Val) :=
  ∀ (B : Chart) [IsStablyUniform B.R] (l : Hom A B), Open l V → Nonempty (Model f l)

theorem Model.over (M : Model f l) {Z : Chart} {u : Hom M.source Z}
    (hu : Open u ((M.x.comp l).spaComap ⁻¹' W)) :
    Set.range (map u ≫ M.i).base = Set.range M.i.base ∩ f.base ⁻¹' (A.point ⁻¹' W) := by
  apply image_of_factor
  rw [hu.image]
  ext y
  simp only [Set.mem_preimage, ← comp_base_apply, M.comm, ← map_comp, point_map]

/-- Restrict a target-local finite étale chart to any rational subdomain of
the original base lying inside it. -/
theorem Model.refine (M : Model f l) (hl : Open l V) (hr : Open r W) (hs : W ⊆ V)
    (hw : W ∈ spaRationalFamily A.pair.plus) : Nonempty (Model f r) := by
  obtain ⟨t, ht, hopen⟩ := hl.relative hr hs
  have ht' := hopen.represents (l.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hw)
  obtain ⟨Z, u, hu, hurep, -⟩ :=
    rational (A := M.source) ((M.x.comp l).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hw)
  have him : ∀ y, (u.comp M.x).spaComap y ∈ l.spaComap ⁻¹' W := by
    rw [Pair.Hom.spaComap_comp]
    rw [Pair.Hom.spaComap_comp] at hurep
    exact hurep.image
  obtain ⟨z, hz, -⟩ := hopen.lift (g := u.comp M.x) him
  change z.comp t = u.comp M.x at hz
  have := hu.immersion
  have := M.imm
  have h₁ := M.over hu
  rw [Pair.Hom.spaComap_comp] at hurep
  have hp := ht'.pushout (s := u) (g := M.x) hurep hz
  refine ⟨⟨Z, z, finite_of_pushout hp M.et, map u ≫ M.i, inferInstance, ?_, ?_⟩⟩
  · rw [h₁, M.image, hl.image, hr.image]
    exact Set.inter_eq_right.mpr (Set.preimage_mono (Set.preimage_mono hs))
  · rw [Category.assoc, M.comm, ← Category.assoc, ← map_comp, ← hz, map_comp,
      Category.assoc, ← map_comp, ht]

end ScottishEighteen.Patch.Chart
end
