module
public import LocalPerfectoid.Questions.Q18.PairRealize

/-! # Finite étale pair pullbacks in the ambient adic category -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.PairSite

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory TensorProduct
open Patch Patch.Chart

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (S : Pair A) (hS : SheafyStages S)

include hS in
omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
/-- The finite tensor product is already complete and has a sheafy pair
because its structural morphism to the original base is finite étale. -/
theorem pull {R T U : Chart} (b : S.Hom T.pair) (hb : b.IsFiniteEtale)
    (r : Chart.Hom R T) (g : Chart.Hom R U) (h : g.IsFiniteEtale) :
    ∃ (W : Chart) (i : Chart.Hom T W) (j : Chart.Hom U W), i.IsFiniteEtale ∧
      IsPullback (morphism i) (morphism j) (morphism r) (morphism g) := by
  let A := R.R
  let B := T.R
  let C := U.R
  let _ : Algebra A B := r.toRingHom.toAlgebra
  let _ : Algebra A C := g.toRingHom.toAlgebra
  have hr : r.toRingHom = algebraMap A B := rfl
  have hg : g.toRingHom = algebraMap A C := rfl
  have : Module.Finite A C := h.finite
  have : Algebra.Etale A C := h.etale
  let _ := moduleTopology B (B ⊗[A] C)
  have : IsModuleTopology B (B ⊗[A] C) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] C)
  let _ := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] C)
  have : IsUniformAddGroup (B ⊗[A] C) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] C) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := ScottishNine.Laurent.complete_tensor (A := A) (D := B) C
  let E := T.pair.finiteAlgebra (B ⊗[A] C)
  let i : T.pair.Hom E := Pair.finiteAlgebra.algebraHom T.pair _
  have hi : i.toRingHom = algebraMap B (B ⊗[A] C) :=
    Pair.finiteAlgebra.algebraHom_toRingHom _ _
  have heta : i.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  have hE := hS _ (heta.comp hb)
  let W : Chart := ⟨_, E, hE⟩
  let ι : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  obtain ⟨j, hj⟩ := h.exists_hom (i.comp r) ι.toRingHom (by
    rw [hg, Pair.Hom.toRingHom_comp, hi, hr, ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact RingHom.ext ι.commutes)
  have hij : i.comp r = j.comp g := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hj, hg, hi, hr,
      ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact (RingHom.ext ι.commutes).symm
  have hp := recover hr hg hi heta hij AlgEquiv.refl (fun x ↦ by rw [hj]; rfl)
  exact ⟨W, i, j, heta, isPullback_ofPair_of_isCompletedPushout R.sheaf T.sheaf U.sheaf hE hp⟩

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2

abbrev patch (B : CommAlgCat.FiniteEtale.{0} A) : Chart :=
  ⟨_, Affinoid.pair S B, chartSheaf S hS B⟩

/-- Pullbacks of the standard objects remain pullbacks among *all* adic
spaces. We only need the essential image for globally finite étale pairs. -/
theorem ambient {X Y Z : Objects A} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : Objects A) (a : W ⟶ X) (b : W ⟶ Y), a ≫ f = b ≫ g ∧
      IsPullback ((realize S hS).map a).left ((realize S hS).map b).left
        ((realize S hS).map f).left ((realize S hS).map g).left := by
  let F := realize S hS
  let t := Affinoid.baseMap S X.unop
  have ht : t.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  obtain ⟨W, i, j, hi, hp⟩ := pull S hS (R := patch S hS Z.unop) (T := patch S hS X.unop)
    (U := patch S hS Y.unop) t ht (Affinoid.lift S f.unop) (Affinoid.lift S g.unop)
    (Affinoid.lift_etale S g.unop)
  let m : W.XSpace ⟶ (F.obj X).left := morphism i
  let n : W.XSpace ⟶ (F.obj Y).left := morphism j
  have hmn : IsPullback m n (F.map f).left (F.map g).left := hp
  have he : m ≫ (F.obj X).hom = comapOfPair (baseSheaf S hS) W.sheaf (i.comp t) := by
    exact (comapOfPair_comp (baseSheaf S hS) (chartSheaf S hS X.unop) W.sheaf t i).symm
  have hj : n ≫ (F.obj Y).hom = m ≫ (F.obj X).hom := by
    rw [← Over.w (F.map f), ← Over.w (F.map g), ← Category.assoc, ← Category.assoc, hmn.w]
  obtain ⟨V, ⟨e⟩⟩ := in_image S hS W.sheaf _ (hi.comp ht)
  let a : V ⟶ X := F.preimage (e.hom ≫ Over.homMk m he)
  let b : V ⟶ Y := F.preimage (e.hom ≫ Over.homMk n (hj.trans he))
  have ha : (F.map a).left = e.hom.left ≫ m := by
    unfold a
    rw [F.map_preimage, Over.comp_left]
    rfl
  have hb : (F.map b).left = e.hom.left ≫ n := by
    unfold b
    rw [F.map_preimage, Over.comp_left]
    rfl
  refine ⟨V, a, b, ?_, ?_⟩
  · apply F.map_injective
    apply Over.OverMorphism.ext
    rw [F.map_comp, F.map_comp, Over.comp_left, Over.comp_left, ha, hb, Category.assoc,
      Category.assoc, hmn.w]
  · let k : (F.obj V).left ≅ W.XSpace := (Over.forget _).mapIso e
    refine hmn.of_iso k.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id, ha]
      change m = k.inv ≫ k.hom ≫ m
      rw [Iso.inv_hom_id_assoc]
    · rw [Iso.refl_hom, Category.comp_id, hb]
      change n = k.inv ≫ k.hom ≫ n
      rw [Iso.inv_hom_id_assoc]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]

end ScottishEighteen.PairSite
end
