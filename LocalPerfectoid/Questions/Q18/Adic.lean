module
public import LocalPerfectoid.Questions.Q18.Huber

/-! # The category of globally affinoid finite étale adic covers

We use actual adic spaces over the base and all morphisms over that base.
Huber's bijection and the finite module topology identify them, on these
objects, with the opposite of the finite étale algebra category.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid
open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory Opposite

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A)
    (B : CommAlgCat.FiniteEtale.{0} A)
local instance topology : UniformSpace B.obj :=
  let _ := moduleTopology A B.obj
  let _ := IsModuleTopology.isTopologicalAddGroup A B.obj
  IsTopologicalAddGroup.rightUniformSpace B.obj

local instance module : IsModuleTopology A B.obj := ⟨rfl⟩

local instance topRing : IsTopologicalRing B.obj :=
  IsModuleTopology.isTopologicalRing A _

local instance uniformGroup : IsUniformAddGroup B.obj := by
  let _ := moduleTopology A B.obj
  let _ := IsModuleTopology.isTopologicalAddGroup A B.obj
  exact isUniformAddGroup_of_addCommGroup

local instance tate : IsTateRing B.obj :=
  IsTateRing.of_isModuleTopology (A := A)

omit [IsTateRing A] [IsStablyUniform A] in
theorem complete :
    CompleteSpace B.obj ∧ T2Space B.obj := by
  have : Module.FinitePresentation A B.obj :=
    Module.FinitePresentation.of_finite_of_finitePresentation A _
  have : Module.Projective A B.obj := Module.Flat.projective_of_finitePresentation
  exact (isNaturallyComplete_iff (A := A) (M := B.obj)).mp
    IsNaturallyComplete.of_projective

local instance comp : CompleteSpace B.obj := (complete B).1
local instance t2 : T2Space B.obj := (complete B).2

local instance stable : IsStablyUniform B.obj :=
  ScottishNine.stablyUniform_finite_etale_complete (A := A)

abbrev overBase := ofPair S
  (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)

abbrev pair := S.finiteAlgebra B.obj

abbrev baseMap := Pair.finiteAlgebra.algebraHom S B.obj

theorem sheafy : IsSheafyForEveryPresentation (pair S B).plus :=
  isSheafyForEveryPresentation_of_isStablyUniform (pair S B).isRingOfIntegralElements

abbrev adic : Over (overBase S) := Over.mk
  (comapOfPair _ (sheafy S B) (baseMap S B))

theorem adic_hom : (adic S B).hom =
    comapOfPair (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)
      (sheafy S B) (baseMap S B) := Over.mk_hom _

theorem etale : AdicSpace.IsFiniteEtale (adic S B).hom :=
  isFiniteEtale_comapOfPair _ _ _ (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _)

variable {B} {C D : CommAlgCat.FiniteEtale.{0} A}

abbrev lift (f : B ⟶ C) : (pair S B).Hom (pair S C) :=
  Pair.finiteAlgebra.lift (baseMap S C) (Pair.finiteAlgebra.algebraHom_toRingHom _ _) f.hom.hom

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] in
theorem lift_comp (f : B ⟶ C) : (lift S f).comp (baseMap S B) = baseMap S C :=
  Pair.finiteAlgebra.lift_comp_algebraHom _ _ _

def adicMap (f : B ⟶ C) : adic S C ⟶ adic S B :=
  Over.homMk (comapOfPair (sheafy S B) (sheafy S C) (lift S f)) (by
    rw [adic_hom, adic_hom, ← comapOfPair_comp, lift_comp])

theorem adicMap_left (f : B ⟶ C) :
    (adicMap S f).left = comapOfPair (sheafy S B) (sheafy S C) (lift S f) :=
  rfl

def realize : (CommAlgCat.FiniteEtale.{0} A)ᵒᵖ ⥤ Over (overBase S) where
  obj X := adic S X.unop
  map f := adicMap S f.unop
  map_id X := by
    apply Over.OverMorphism.ext
    have e : lift S (𝟙 X.unop) = Pair.Hom.id (pair S X.unop) := by
      apply Pair.Hom.ext
      rw [lift, Pair.finiteAlgebra.lift_toRingHom, Pair.Hom.toRingHom_id]
      rfl
    rw [adicMap_left, Over.id_left]
    change comapOfPair _ _ (lift S (𝟙 X.unop)) = _
    rw [e, comapOfPair_id]
    rfl
  map_comp {X Y Z} f g := by
    apply Over.OverMorphism.ext
    have e : lift S (g.unop ≫ f.unop) = (lift S f.unop).comp (lift S g.unop) := by
      apply Pair.Hom.ext
      simp only [lift, Pair.Hom.toRingHom_comp, Pair.finiteAlgebra.lift_toRingHom]
      rfl
    rw [adicMap_left, Over.comp_left, adicMap_left, adicMap_left, ← comapOfPair_comp]
    rw [unop_comp, e]

instance : (realize S).Faithful where
  map_injective {X Y} f g he := by
    have h : (adicMap S f.unop).left = (adicMap S g.unop).left :=
      congrArg Over.Hom.left he
    rw [adicMap_left, adicMap_left] at h
    have he' := congrArg (ofPairHomEquiv (sheafy S Y.unop) (sheafy S X.unop)) h
    rw [ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair] at he'
    have hφ := congrArg Pair.Hom.toRingHom he'
    simp only [lift, Pair.finiteAlgebra.lift_toRingHom] at hφ
    apply Quiver.Hom.unop_inj
    apply InducedCategory.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (fun a ↦ DFunLike.congr_fun hφ a)

instance : (realize S).Full where
  map_surjective {X Y} f := by
    change adic S X.unop ⟶ adic S Y.unop at f
    let ψ := ofPairHomEquiv (sheafy S Y.unop) (sheafy S X.unop) f.left
    have hw : ψ.comp (baseMap S Y.unop) = baseMap S X.unop := by
      let h := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
      have e := congrArg (ofPairHomEquiv h (sheafy S X.unop)) (Over.w f)
      rw [adic_hom, adic_hom, ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair,
        ofPairHomEquiv_comapOfPair] at e
      exact e
    let χ := baseMap S X.unop
    let e := Pair.finiteAlgebra.homEquiv (B := Y.unop.obj) χ
      (Pair.finiteAlgebra.algebraHom_toRingHom _ _)
    let g : Y.unop ⟶ X.unop := ObjectProperty.homMk (CommAlgCat.ofHom (e ⟨ψ, hw⟩))
    have h : lift S g = ψ := by
      change Pair.finiteAlgebra.lift χ _ (e ⟨ψ, hw⟩) = ψ
      rw [← Pair.finiteAlgebra.homEquiv_symm_apply]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨ψ, hw⟩)
    refine ⟨g.op, Over.OverMorphism.ext ?_⟩
    change (adicMap S g).left = f.left
    rw [adicMap_left, h]
    exact comapOfPair_ofPairHomEquiv _ _ _

/-- The full subcategory of the over category, including isomorphic objects. -/
abbrev Covers := (realize S).EssImageSubcategory

def equivalence : (CommAlgCat.FiniteEtale.{0} A)ᵒᵖ ≌ Covers S :=
  (realize S).toEssImage.asEquivalence

theorem etale_cover (Y : Covers S) : AdicSpace.IsFiniteEtale Y.obj.hom := by
  obtain ⟨X, ⟨e⟩⟩ := Y.property
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@AdicSpace.IsFiniteEtale) _ _).mpr (etale S X.unop)

theorem includes_aux (C : CommAlgCat.FiniteEtale A) {D : Type} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D]
    [IsHuberRing D] {T : Pair D} (hT : IsSheafyForEveryPresentation T.plus)
    (φ : S.Hom T) (hφ : φ.IsFiniteEtale)
    (i : C.obj →+* D) (j : D →+* C.obj)
    (hi : i.comp (baseMap S C).toRingHom = φ.toRingHom)
    (hj : j.comp φ.toRingHom = (baseMap S C).toRingHom)
    (hij : i.comp j = RingHom.id D) (hji : j.comp i = RingHom.id C.obj) :
    (realize S).essImage (Over.mk (comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hT φ)) := by
  obtain ⟨u, hu⟩ := (Pair.finiteAlgebra.isFiniteEtale_algebraHom S C.obj).exists_hom φ i hi
  obtain ⟨v, hv⟩ := hφ.exists_hom (baseMap S C) j hj
  have huv : u.comp v = Pair.Hom.id T := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, hv, Pair.Hom.toRingHom_id]
    exact hij
  have hvu : v.comp u = Pair.Hom.id (pair S C) := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, hv, Pair.Hom.toRingHom_id]
    exact hji
  have hc : v.comp φ = baseMap S C := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hv, hj]
  let e : ofPair (pair S C) (sheafy S C) ≅ ofPair T hT :=
    { hom := comapOfPair hT (sheafy S C) v
      inv := comapOfPair (sheafy S C) hT u
      hom_inv_id := by rw [← comapOfPair_comp, hvu, comapOfPair_id]
      inv_hom_id := by rw [← comapOfPair_comp, huv, comapOfPair_id] }
  refine ⟨op C, ⟨Over.isoMk e ?_⟩⟩
  change comapOfPair hT (sheafy S C) v ≫ comapOfPair
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hT φ = _
  rw [← comapOfPair_comp, hc]
  rfl

/-- This category contains the spectrum of *every* finite étale Huber
pair over S, for its own topology and its given plus ring. -/
theorem includes {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsHuberRing D] {T : Pair D} (hT : IsSheafyForEveryPresentation T.plus)
    (φ : S.Hom T) (hφ : φ.IsFiniteEtale) :
    (realize S).essImage (Over.mk (comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hT φ)) := by
  let := φ.toRingHom.toAlgebra
  have hf : Module.Finite A D := hφ.finite
  have he : Algebra.Etale A D := RingHom.etale_algebraMap.mp hφ.etale
  let C : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A D, hf, he⟩
  apply includes_aux S C hT φ hφ (RingHom.id D) (RingHom.id D)
  · rw [baseMap, Pair.finiteAlgebra.algebraHom_toRingHom]
    rfl
  · rw [baseMap, Pair.finiteAlgebra.algebraHom_toRingHom]
    rfl
  · rfl
  · rfl

open PreGaloisCategory

theorem cont_aut {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (F : D ⥤ FintypeCat.{0}) :
    Continuous (((Functor.whiskeringLeft _ _ _).obj G).mapAut F) := by
  rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding _).isInducing,
    continuous_pi_iff]
  intro X
  change Continuous fun a ↦ autEmbedding F a (G.obj X)
  exact (continuous_apply _).comp (autEmbedding_isClosedEmbedding _).continuous

/-- Transport of the fundamental group along an equivalence. -/
def autEquiv {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) [G.IsEquivalence] (F : D ⥤ FintypeCat.{0}) :
    Aut F ≃ₜ* Aut (G ⋙ F) where
  __ := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ _).obj G)).autMulEquivOfFullyFaithful F
  continuous_toFun := cont_aut G F
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := ((Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ _).obj G)).autMulEquivOfFullyFaithful F).toEquiv)
    (cont_aut G F)

open AlgebraicGeometry TauCeti.FiniteEtaleScheme

def toScheme : Covers S ≌ FiniteEtaleScheme (Spec (.of A)) :=
  (equivalence S).symm.trans (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A))

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

abbrev geometricFibre : Covers S ⥤ FintypeCat :=
  (toScheme S).functor ⋙ fiber x

def monodromy : Aut (fiber x) ≃ₜ* Aut (geometricFibre S x) :=
  autEquiv (toScheme S).functor (fiber x)

open scoped FintypeCatDiscrete
open Matrix

variable [ConnectedSpace (Spec (.of A))]

/-- The Galois equivalence for the full category of globally affinoid
finite étale adic covers. -/
def classification : Covers S ≌ ContAction FintypeCat.{0} (Aut (geometricFibre S x)) :=
  ((equivalence S).symm.trans (Frames.equiv x)).trans
    (ContAction.resEquiv FintypeCat (monodromy S x)).symm

/-- The action in the classification is the action by evaluation of
automorphisms of the geometric fibre functor. -/
theorem classification_action (Y : Covers S) (g : Aut (geometricFibre S x)) :
    (((classification S x).functor.obj Y).obj.ρ g).asHom = g.asIso.hom.app Y := by
  obtain ⟨h, rfl⟩ := (monodromy S x).surjective g
  change (((Frames.equiv x).functor.obj ((equivalence S).inverse.obj Y)).obj.ρ
      ((monodromy S x).symm (monodromy S x h))).asHom = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

variable {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

abbrev algebraic := ρ.comp (monodromy S x).toMonoidHom

omit [ConnectedSpace (Spec (.of A))] in
include hc in
theorem entries (i j : Fin d) :
    Continuous (fun g ↦ algebraic S x ρ g i j) :=
  (hc i j).comp (monodromy S x).continuous

abbrev algebra (n : ℕ) := Frames.cover x (algebraic S x ρ) (entries S x ρ hc) n

abbrev stage (n : ℕ) : Covers S := (equivalence S).functor.obj (op (algebra S x ρ hc n))

abbrev project (i j : ℕ) (h : i ≤ j) : stage S x ρ hc j ⟶ stage S x ρ hc i :=
  (equivalence S).functor.map
    (Frames.restriction x (algebraic S x ρ) (entries S x ρ hc) i j h).op

/-- Identification of the adic fibre as the full set of frames. -/
def frame (n : ℕ) : (classification S x).functor.obj (stage S x ρ hc n) ≅
    Frames.action ρ hc n :=
  (classification S x).counitIso.app (Frames.action ρ hc n)

theorem frame_natural (i j : ℕ) (h : i ≤ j) :
    (classification S x).functor.map (project S x ρ hc i j h) ≫ (frame S x ρ hc i).hom =
      (frame S x ρ hc j).hom ≫ Frames.transition ρ hc i j h :=
  (classification S x).counitIso.hom.naturality (Frames.transition ρ hc i j h)

theorem finite_transition (i j : ℕ) (h : i ≤ j) :
    AdicSpace.IsFiniteEtale (project S x ρ hc i j h).hom.left :=
  Frames.adic_etale x (algebraic S x ρ) (entries S x ρ hc) S i j h

theorem onto_transition (i j : ℕ) (h : i ≤ j) :
    Function.Surjective (project S x ρ hc i j h).hom.left.hom.base :=
  Frames.adic_surjective x (algebraic S x ρ) (entries S x ρ hc) S i j h

theorem onto_base (i : ℕ) :
    Function.Surjective (stage S x ρ hc i).obj.hom.hom.base :=
  Frames.adic_surjective_base x (algebraic S x ρ) (entries S x ρ hc) S i

variable {π : A} (hπ : IsPseudoUniformizer π)

abbrev completed :=
  Frames.Total x (algebraic S x ρ) (entries S x ρ hc) hπ

theorem perfectoid_iff (hp : IsUnit (p : A) ∨ (p : A) = 0) :
    Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ) ↔ TraceCriterion p
      (fun i ↦ ↥(algebra S x ρ hc i).obj)
      (Frames.map x (algebraic S x ρ) (entries S x ρ hc)) := by
  have : IsUniform A := IsStablyUniform.isUniform
  exact Frames.perfectoid_iff x (algebraic S x ρ) (entries S x ρ hc) hπ hp

end ScottishEighteen.Affinoid
end
