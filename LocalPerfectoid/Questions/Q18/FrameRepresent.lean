module

public import LocalPerfectoid.Questions.Q18.AboveFrame

/-! # Representing frames on the small étale site -/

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

abbrev standard (S : Pair R) (D : CommAlgCat.FiniteEtale.{0} R) :=
  (equivalence S).functor.obj (op D)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem all_tests {B C : CommAlgCat.FiniteEtale.{0} R} {P : (Etale S)ᵒᵖ ⥤ Type}
    (hp : Presieve.IsSheaf (etaleSite S) P)
    (hq : Function.Surjective (Affinoid.adic S B).hom.hom.base)
    {z : P.obj (op (obj (standard S C)))} (h : Above (obj (standard S B)) P z)
    (Z : Etale S) : Works Z P z := by
  let s : Hom (std S) (chart S B) := baseMap S B
  let t : Hom (std S) (chart S C) := baseMap S C
  let l : Hom (std S) (std S) := Pair.Hom.id S
  have hid : morphism l = 𝟙 _ := InducedCategory.hom_ext (Chart.map_id (std S))
  have hl : PreAdicSpace.IsOpenImmersion (map l) := by unfold l; rw [Chart.map_id]; infer_instance
  have hl' : IsEtaleLocalDescription (morphism l) := hid.symm ▸ idEtale S
  have he : IsEtaleLocalDescription (morphism s ≫ morphism l) := by
    rw [hid, Category.comp_id]
    exact etale (obj (standard S B))
  have hg : IsEtaleLocalDescription (morphism t ≫ morphism l) := by
    rw [hid, Category.comp_id]
    exact etale (obj (standard S C))
  have hb : obj (standard S B) = object he := by
    change object (f := morphism s) _ = _
    congr 1
    rw [hid, Category.comp_id]
  have hc : obj (standard S C) = object hg := by
    change object (f := morphism t) _ = _
    congr 1
    rw [hid, Category.comp_id]
  rw [hb] at h
  have heq : ∀ {Y : Etale S}, Y = object hg →
      ∀ {u : P.obj (op Y)}, Above (object he) P u → Works Z P u := by
    rintro _ rfl u hu
    have hs : s.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
    have ht : t.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
    have hw := local_works hl hs hq ht hp hu hl'
    let a : Z ⟶ object hl' := over Z.obj.hom (by
      change Z.obj.hom ≫ morphism l = Z.obj.hom
      rw [hid, Category.comp_id])
    exact hw.global hp a
  exact heq hc h

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    [ConnectedSpace (Spec (.of R))] [Fact p.Prime]

abbrev finiteFrame (x : Spec (.of Ω) ⟶ Spec (.of R)) (L : AbSheaf (S := S))
    (p d n : ℕ) (T : Covers S) := Frame (geometricFibre S x) (onFinite x L) p d n T

def universalFrame {C : CommAlgCat.FiniteEtale.{0} R}
    (h : FiniteLocal L (Vectors p d n))
    (φ : ∀ T, (T ⟶ standard S C) ≃ finiteFrame x L p d n T) :
    FullFrame L p d n (obj (standard S C)) :=
  ⟨_, full_of_finite x h (φ _ (𝟙 _))⟩

theorem frame_works {C : CommAlgCat.FiniteEtale.{0} R}
    (h : FiniteLocal L (Vectors p d n))
    (φ : ∀ T, (T ⟶ standard S C) ≃ finiteFrame x L p d n T)
    (nat : ∀ (T V : Covers S) (f : V ⟶ T) (a : T ⟶ standard S C),
      φ V (f ≫ a) = restrictFrame f (φ T a))
    (Z : Etale S) :
    Works Z (frames L p d n) (Y := obj (standard S C)) (universalFrame x h φ) := by
  obtain ⟨B, hB, ⟨e⟩⟩ := split_affine x h
  apply all_tests (frames_sheaf L p d n) hB
  have hv {T : Covers S} (f : T ⟶ standard S C) (j : Fin d) :
      L.obj.map (lift f).op ((universalFrame x h φ).val j) = (φ T f).val j := by
    have ht := nat _ _ f (𝟙 _)
    rw [Category.comp_id] at ht
    exact congrArg (fun w ↦ w.val j) ht.symm
  apply above_of_constant e
  · intro T b c he
    apply (φ T).injective
    exact Subtype.ext (funext fun j ↦ (hv b j).symm.trans ((he j).trans (hv c j)))
  · intro m hm
    obtain ⟨w, hw⟩ := basis_frame x e m hm
    exact ⟨(φ _).symm w, fun j ↦ (hv _ j).trans
      ((congrArg (fun v ↦ v.val j) ((φ _).apply_symm_apply w)).trans (hw j))⟩

def fullEquiv {C : CommAlgCat.FiniteEtale.{0} R}
    (h : FiniteLocal L (Vectors p d n))
    (φ : ∀ T, (T ⟶ standard S C) ≃ finiteFrame x L p d n T)
    (nat : ∀ (T V : Covers S) (f : V ⟶ T) (a : T ⟶ standard S C),
      φ V (f ≫ a) = restrictFrame f (φ T a))
    (Z : Etale S) :
    (Z ⟶ obj (standard S C)) ≃ FullFrame L p d n Z :=
  Equiv.ofBijective (fun u ↦ pullFrame u (universalFrame x h φ)) (by
    have hw := frame_works x h φ nat Z
    exact ⟨fun _ b he ↦ (hw (pullFrame b (universalFrame x h φ))).unique he rfl,
      fun w ↦ (hw w).exists⟩)

end ScottishEighteen.Affinoid.Site
end
