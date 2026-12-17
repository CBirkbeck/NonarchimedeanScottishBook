module

public import LocalPerfectoid.Questions.Q39.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Comp
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Functors

/-! # Maps on cohomology of opens with a change of coefficient sheaf

A continuous map, a map of abelian sheaves into the direct image and
an inclusion into an inverse image induce a map in every degree. These
maps respect restriction and the Mayer-Vietoris boundary.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Inverse

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.CategoryTheory

universe u
abbrev Ab (X : TopCat.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
variable {X Y Z : TopCat.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {F : Ab X} {G : Ab Y} {H : Ab Z}

abbrev push := (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

abbrev pb := (Opens.map f).sheafPullback AddCommGrpCat.{u}
  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

abbrev adj := (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

abbrev free := (Opens.map f).freeYonedaSheafToSheafPullback
  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

variable (a : F ⟶ (push f).obj G)
  {U U' : Opens X} {V V' : Opens Y} {W : Opens Z}

def mate : (pb f).obj F ⟶ G := ((adj f).homEquiv F G).symm a

def map (n : ℕ) (h : V ≤ (Opens.map f).obj U) : F.H' n U ⟶ G.H' n V :=
  Sheaf.H'.pullback (pb f) (free f) F n (homOfLE h) ≫
    ((Sheaf.cohomologyPresheafFunctor _ n).map (mate f a)).app (op V)

abbrev pull (n : ℕ) (h : V ≤ (Opens.map f).obj U) : F.H' n U →+ G.H' n V :=
  (map f a n h).hom

theorem sections (h : V ≤ (Opens.map f).obj U) (z : F.H' 0 U) :
    cohomologyZeroSectionsEquiv G V (pull f a 0 h z) =
      G.obj.map (homOfLE h).op (a.hom.app (op U) (cohomologyZeroSectionsEquiv F U z)) := by
  refine (cohomologyZeroSectionsEquiv_naturality_right (mate f a) V
    (Sheaf.H'.pullback (pb f) (free f) F 0 (homOfLE h) z)).trans ?_
  have e := Sheaf.H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (Opens.map f) F (homOfLE h) z
  refine (congrArg ((mate f a).hom.app (op V)) e).trans ?_
  refine (ConcreteCategory.congr_hom ((mate f a).hom.naturality (homOfLE h).op) _).trans ?_
  have he := ((adj f).homEquiv F G).apply_symm_apply a
  exact congrArg (G.obj.map (homOfLE h).op)
    (ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app (op U)) he) _)

theorem map_res (n : ℕ) (h : V ≤ (Opens.map f).obj U) (i : V' ≤ V) :
    map f a n h ≫ (G.cohomologyPresheaf n).map (homOfLE i).op =
      map f a n (i.trans h) := by
  let t := (Sheaf.cohomologyPresheafFunctor _ n).map (mate f a)
  have hn := t.naturality (homOfLE i).op
  unfold map
  dsimp only [Functor.comp_obj, Sheaf.cohomologyPresheaf, t] at hn ⊢
  rw [Category.assoc, ← hn, ← Category.assoc, Sheaf.H'.pullback_comp_map]
  rfl

theorem res_map (n : ℕ) (i : U' ≤ U) (h : V ≤ (Opens.map f).obj U') :
    (F.cohomologyPresheaf n).map (homOfLE i).op ≫ map f a n h =
      map f a n (h.trans ((Opens.map f).map (homOfLE i)).le) := by
  unfold map
  rw [← Category.assoc, Sheaf.H'.map_comp_pullback]
  rfl

theorem res_pull (n : ℕ) (h : V ≤ (Opens.map f).obj U) (i : V' ≤ V) (z : F.H' n U) :
    Mayer.res G n i (pull f a n h z) = pull f a n (i.trans h) z :=
  ConcreteCategory.congr_hom (map_res f a n h i) z

theorem pull_res (n : ℕ) (i : U' ≤ U) (h : V ≤ (Opens.map f).obj U') (z : F.H' n U) :
    pull f a n h (Mayer.res F n i z) = pull f a n
      (h.trans ((Opens.map f).map (homOfLE i)).le) z :=
  ConcreteCategory.congr_hom (res_map f a n i h) z

theorem pre_inf (h : V ≤ (Opens.map f).obj U) (h' : V' ≤ (Opens.map f).obj U') :
    V ⊓ V' ≤ (Opens.map f).obj (U ⊓ U') := inf_le_inf h h'

theorem pre_sup (h : V ≤ (Opens.map f).obj U) (h' : V' ≤ (Opens.map f).obj U') :
    V ⊔ V' ≤ (Opens.map f).obj (U ⊔ U') := sup_le_sup h h'

theorem pull_boundary (n : ℕ) (h : V ≤ (Opens.map f).obj U) (h' : V' ≤ (Opens.map f).obj U')
    (z : F.H' n (U ⊓ U')) :
    pull f a (n + 1) (pre_sup f h h') (Mayer.boundary F n U U' z) =
      Mayer.boundary G n V V' (pull f a n (pre_inf f h h') z) := by
  let ψ : (Opens.mayerVietorisSquare V V').toSquare ⟶
      (Opens.mayerVietorisSquare U U').toSquare.map (Opens.map f) :=
    { τ₁ := homOfLE (pre_inf f h h')
      τ₂ := homOfLE h
      τ₃ := homOfLE h'
      τ₄ := homOfLE (pre_sup f h h') }
  have e := Sheaf.H'.δ_comp_pullback (pb f) (free f)
    (Opens.mayerVietorisSquare U U') (Opens.mayerVietorisSquare V V') ψ F n (n + 1) rfl
  exact (congrArg (((Sheaf.cohomologyPresheafFunctor _ (n + 1)).map (mate f a)).app _)
    (ConcreteCategory.congr_hom e z)).trans
    (ConcreteCategory.congr_hom
      ((Opens.mayerVietorisSquare V V').δ_naturality_right _ (mate f a) n (n + 1) rfl) _)

variable (b : G ⟶ (push g).obj H)

def compose : F ⟶ (push (g ≫ f)).obj H := a ≫ (push f).map b

abbrev comparison : pb f ⋙ pb g ≅ pb (g ≫ f) :=
  Functor.sheafPullbackComp (Opens.map f) (Opens.map g) AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology Z)

theorem mate_comp :
    (pb g).map (mate f a) ≫ mate g b =
      (comparison f g).hom.app F ≫ mate (g ≫ f) (compose f g a b) := by
  apply ((adj g).homEquiv _ H).injective
  apply ((adj f).homEquiv F ((push g).obj H)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right (adj f)]
  have h₁ : (adj f).homEquiv F G (mate f a) = a := Equiv.apply_symm_apply _ _
  have h₂ : (adj g).homEquiv G H (mate g b) = b := Equiv.apply_symm_apply _ _
  rw [h₁, h₂]
  refine (((adj (g ≫ f)).homEquiv _ _).apply_symm_apply (compose f g a b)).symm.trans ?_
  have he : (adj (g ≫ f)).unit.app F = (adj f).unit.app F ≫
      (push f).map ((adj g).unit.app _ ≫ (push g).map ((comparison f g).hom.app F)) :=
    Functor.sheafAdjunctionContinuous_comp_unit_app (Opens.map f) (Opens.map g) AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z) F
  simp only [Adjunction.homEquiv_apply, he, Functor.map_comp]
  rfl

theorem pre_comp (h : V ≤ (Opens.map f).obj U) (k : W ≤ (Opens.map g).obj V) :
    W ≤ (Opens.map (g ≫ f)).obj U :=
  k.trans ((Opens.map g).map (homOfLE h)).le

theorem base_comp (F : Ab X) (n : ℕ) (h : V ≤ (Opens.map f).obj U)
    (k : W ≤ (Opens.map g).obj V) :
    Sheaf.H'.pullback (pb f) (free f) F n (homOfLE h) ≫
      Sheaf.H'.pullback (pb g) (free g) ((pb f).obj F) n (homOfLE k) ≫
      ((Sheaf.cohomologyPresheafFunctor _ n).map ((comparison f g).hom.app F)).app (op W) =
    Sheaf.H'.pullback (pb (g ≫ f)) (free (g ≫ f)) F n (homOfLE (pre_comp f g h k)) :=
  Sheaf.H'.pullback_comp_pullback_sheafPullback
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (L := Opens.grothendieckTopology Z) (Opens.map f) (Opens.map g) F n (homOfLE h) (homOfLE k)

/-- Functoriality for two maps, also allowing smaller opens at both steps. -/
theorem map_comp (n : ℕ) (h : V ≤ (Opens.map f).obj U) (k : W ≤ (Opens.map g).obj V) :
    map f a n h ≫ map g b n k = map (g ≫ f) (compose f g a b) n (pre_comp f g h k) := by
  unfold map
  rw [Category.assoc, Sheaf.H'.pullback_naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    mate_comp f g a b, Functor.map_comp, NatTrans.comp_app, ← Category.assoc _ _ _,
    ← base_comp f g F n h k]
  simp only [Category.assoc]

theorem pull_comp (n : ℕ) (h : V ≤ (Opens.map f).obj U) (k : W ≤ (Opens.map g).obj V)
    (z : F.H' n U) :
    pull g b n k (pull f a n h z) = pull (g ≫ f) (compose f g a b) n (pre_comp f g h k) z :=
  ConcreteCategory.congr_hom (map_comp f g a b n h k) z

abbrev counit (X : TopCat.{u}) : pb (𝟙 X) ⟶ 𝟭 (Ab X) := (adj (𝟙 X)).counit

theorem mate_id (F : Ab X) : mate (𝟙 X) (G := F) (𝟙 F) = (counit X).app F := by
  unfold mate
  erw [Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_id, Category.id_comp]

theorem free_counit (U : Opens X) :
    (free (𝟙 X)).app U ≫ (counit X).app _ = 𝟙 ((freeYonedaSheafFunctor _).obj U) := by
  let C := freeYonedaSheafFunctor (Opens.grothendieckTopology X)
  apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U (C.obj U)).injective
  erw [freeYonedaSheafSectionsEquiv_naturality_right]
  have h := Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X) (Opens.map (𝟙 X)) U
  refine (congrArg (((counit X).app _).hom.app (op U)) h).trans ?_
  have he := ((adj (𝟙 X)).homEquiv (C.obj U) (C.obj U)).apply_symm_apply (𝟙 _)
  erw [show ((adj (𝟙 X)).homEquiv (C.obj U) (C.obj U)).symm (𝟙 _) = _ from mate_id _] at he
  exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app (op U)) he) _

theorem map_id (F : Ab X) (n : ℕ) (U : Opens X) :
    map (𝟙 X) (G := F) (𝟙 F) n (U := U) (V := U) le_rfl = 𝟙 (F.H' n U) := by
  erw [map, mate_id, Sheaf.H'.pullback_comp_map_app]
  apply AddCommGrpCat.ext
  intro z
  erw [Sheaf.H'.pullback_apply]
  change Abelian.Ext ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U) F n at z
  change (Abelian.Ext.mk₀ ((freeYonedaSheafFunctor _).map (𝟙 U) ≫
      (free (𝟙 X)).app U ≫ (counit X).app _)).comp
    (Abelian.Ext.mapExactFunctor (𝟭 _) z) (zero_add n) = z
  erw [free_counit, CategoryTheory.Functor.map_id, Category.id_comp, Abelian.Ext.id_mapExactFunctor]
  simp

theorem pull_id (F : Ab X) (n : ℕ) (U : Opens X) (z : F.H' n U) :
    pull (𝟙 X) (G := F) (𝟙 F) n (U := U) (V := U) le_rfl z = z :=
  ConcreteCategory.congr_hom (map_id F n U) z

section Naturality

variable {F' : Ab X} {G' : Ab Y} (a' : F' ⟶ (push f).obj G')
  (u : F ⟶ F') (v : G ⟶ G') (e : u ≫ a' = a ≫ (push f).map v)

include e in
theorem mate_naturality :
    (pb f).map u ≫ mate f a' = mate f a ≫ v := by
  apply ((adj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  unfold mate
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include e in
theorem map_naturality (n : ℕ) (h : V ≤ (Opens.map f).obj U) :
    ((Sheaf.cohomologyPresheafFunctor _ n).map u).app (op U) ≫ map f a' n h =
      map f a n h ≫ ((Sheaf.cohomologyPresheafFunctor _ n).map v).app (op V) := by
  unfold map
  rw [Sheaf.H'.pullback_naturality_assoc, Category.assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, mate_naturality f a a' u v e,
    Functor.map_comp, NatTrans.comp_app]

include e in
theorem pull_naturality (n : ℕ) (h : V ≤ (Opens.map f).obj U) (z : F.H' n U) :
    pull f a' n h (((Sheaf.cohomologyPresheafFunctor _ n).map u).app (op U) z) =
      ((Sheaf.cohomologyPresheafFunctor _ n).map v).app (op V) (pull f a n h z) :=
  ConcreteCategory.congr_hom (map_naturality f a a' u v e n h) z

end Naturality

/-- On the top open this agrees with the map on whole-space cohomology. -/
theorem pull_top (n : ℕ) (z : F.H' n ⊤) :
    (G.cohomologyPresheafObjIsoH n isTerminalTop).hom
        (pull f a n (U := ⊤) (V := ⊤) le_rfl z) =
      Sheaf.H.map (mate f a) n
        (Sheaf.H.pullback (pb f)
          ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) _).inv
          F n ((F.cohomologyPresheafObjIsoH n isTerminalTop).hom z)) := by
  let y := Sheaf.H'.pullback (pb f) (free f) F n (U := ⊤) (V := ⊤) (𝟙 _) z
  have h := ConcreteCategory.congr_hom
    ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology Y) n
      isTerminalTop).hom.naturality (mate f a)) y
  exact h.trans (congrArg (Sheaf.H.map (mate f a) n)
    (Sheaf.cohomologyPresheafObjIsoH_hom_pullback_sheafPullback (Opens.map f)
      isTerminalTop isTerminalTop F n z))

/-- Restriction through an arbitrary commutative square of opens. -/
theorem pull_square (n : ℕ) (h : V ≤ (Opens.map f).obj U)
    (h' : V' ≤ (Opens.map f).obj U') (i : U' ≤ U) (j : V' ≤ V) (z : F.H' n U) :
    Mayer.res G n j (pull f a n h z) = pull f a n h' (Mayer.res F n i z) :=
  (res_pull f a n h j z).trans (pull_res f a n i h' z).symm

theorem pull_congr {f' : Y ⟶ X} {a' : F ⟶ (push f').obj G}
    (e : f = f') (ha : HEq a a') (n : ℕ) (h : V ≤ (Opens.map f).obj U)
    (h' : V ≤ (Opens.map f').obj U) : pull f a n h = pull f' a' n h' := by
  subst f'
  rw [eq_of_heq ha]

theorem pull_comp_of_eq {t : Z ⟶ X} {c : F ⟶ (push t).obj H}
    (e : g ≫ f = t) (he : HEq (compose f g a b) c)
    (n : ℕ) (h : V ≤ (Opens.map f).obj U) (k : W ≤ (Opens.map g).obj V)
    (r : W ≤ (Opens.map t).obj U) (z : F.H' n U) :
    pull g b n k (pull f a n h z) = pull t c n r z := by
  rw [pull_comp, pull_congr _ _ e he n _ r]

theorem pull_id_res (F : Ab X) (n : ℕ) (h : U' ≤ U) (z : F.H' n U) :
    pull (𝟙 X) (G := F) (𝟙 F) n (U := U) (V := U') h z = Mayer.res F n h z := by
  have he := res_pull (𝟙 X) (G := F) (𝟙 F) n (U := U) (V := U) le_rfl h z
  erw [pull_id] at he
  exact he.symm

end ScottishThirtyNine.Inverse
end
