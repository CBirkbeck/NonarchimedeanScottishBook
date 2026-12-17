module

public import LocalPerfectoid.Questions.Q18.FramePoint

/-! # Frames on finite étale covers and on the small étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames FibreSite AlgebraicGeometry

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V Z : Etale S} {p d n : ℕ}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {T W C : Covers S}

theorem common (a : U ⟶ obj T) (b : U ⟶ obj W) :
    ∃ (C : Covers S) (i : C ⟶ T) (j : C ⟶ W) (k : U ⟶ obj C),
      k ≫ lift i = a ∧ k ≫ lift j = b := by
  let X : Covers S := ⟨Over.mk (𝟙 (overBase S)), (covers_iff S _).mpr
    (isFiniteEtale_id (IsAnalytic.ofPair _ _))⟩
  let t : T ⟶ X := ObjectProperty.homMk (Over.homMk T.obj.hom (Category.comp_id _))
  let w : W ⟶ X := ObjectProperty.homMk (Over.homMk W.obj.hom (Category.comp_id _))
  obtain ⟨D, i, j, k, -, h₁, h₂⟩ := over_square S t w a b
    (ext ((Over.w a.hom).trans (Over.w b.hom).symm))
  exact ⟨D, i, j, k, h₁, h₂⟩

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    [ConnectedSpace (Spec (.of R))]

include x in
theorem split_affine {M : Type} [AddCommGroup M] [Finite M] (h : FiniteLocal L M) :
    ∃ (D : CommAlgCat.FiniteEtale.{0} R), Function.Surjective (Affinoid.adic S D).hom.hom.base ∧
      Nonempty (Trivialization L (obj ((equivalence S).functor.obj (op D))) M) := by
  obtain ⟨B, hB, hs, -⟩ := connected_split x S R
  have : ConnectedSpace (Affinoid.adic S B).left.obj := hB
  have : ConnectedSpace (overBase S).obj :=
    hs.connectedSpace (Affinoid.adic S B).hom.hom.base.hom.continuous
  obtain ⟨T, ⟨t⟩, ⟨e⟩⟩ := split x h
  let D := (equivalence S).inverse.obj T
  let a := (equivalence S).counitIso.app T
  have : Nonempty (Affinoid.adic S D.unop).left.obj := ⟨a.inv.hom.left.hom.base t⟩
  exact ⟨D.unop, (Affinoid.etale S D.unop).surjective_of_nonempty_of_preconnectedSpace,
    ⟨e.pull (lift a.hom)⟩⟩

abbrev tuple (w : Frame (geometricFibre S x) (onFinite x L) p d n W) :
    Fin d → Sections L (obj W) := w.val

theorem basis_above (e : Trivialization L (obj T) (Vectors p d n))
    (a : U ⟶ obj T) (b : U ⟶ obj W) (w : Frame (geometricFibre S x) (onFinite x L) p d n W)
    (y : (space U).obj) :
    IsBasis p n (fun j ↦ e.coordinates a (L.obj.map b.op (tuple x w j)) y) := by
  obtain ⟨C, i, j, k, rfl, rfl⟩ := common a b
  have h := point_basis x e i (restrictFrame j w) (base k y)
  have he (m : Fin d) :
      e.coordinates (k ≫ lift i) (L.obj.map (k ≫ lift j).op (tuple x w m)) y =
        e.coordinates (lift i) ((restrictFrame j w).val m) (base k y) := by
    rw [op_comp, L.obj.map_comp, AddCommGrpCat.comp_apply, e.natural]
    rfl
  rw [funext he]
  exact h

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem full_of_finite [Fact p.Prime] (h : FiniteLocal L (Vectors p d n))
    (w : Frame (geometricFibre S x) (onFinite x L) p d n W) :
    FrameTest L p d n (obj W) (tuple x w) := by
  obtain ⟨D, hs, ⟨e⟩⟩ := split_affine x h
  let Y := (equivalence S).functor.obj (op D)
  let s : Hom (std S) (chart S D) := baseMap S D
  have ht : s.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  have hd : IsEtaleLocalDescription (morphism s) := .of_isFiniteEtale (Affinoid.etale S D)
  intro V a f m hv hm
  obtain ⟨Z, b, c, ⟨z⟩⟩ := meeting ht hs hd V hv.some
  let r : Z ⟶ obj Y := b
  obtain ⟨σ, hσ⟩ := basis_above x e r (c ≫ a) w z
  let φ := compare f e c r z
  refine ⟨σ.trans φ.symm, fun j ↦ φ.injective ?_⟩
  change φ (m j) = φ (φ.symm (σ _))
  rw [AddEquiv.apply_symm_apply, ← hσ]
  change e.coordinates r (f.sectionMap c (m j)) z = e.coordinates r _ z
  rw [op_comp, L.obj.map_comp, AddCommGrpCat.comp_apply, hm, f.section_natural, Category.comp_id]

end ScottishEighteen.Affinoid.Site
end
