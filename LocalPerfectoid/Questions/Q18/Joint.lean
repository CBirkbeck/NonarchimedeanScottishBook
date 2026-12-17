module

public import LocalPerfectoid.Questions.Q18.FiniteSite
public import TauCeti.AlgebraicGeometry.FiniteEtale.Conservative

/-! # Covers in the finite étale site are jointly surjective families -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.FiniteEtaleScheme CategoryTheory AlgebraicGeometry Opposite

theorem joint_congr {I : Type*} {X X' : Type*} {Y Y' : I → Type*}
    (e : X ≃ X') (d : ∀ i, Y i ≃ Y' i) (f : ∀ i, Y i → X) (g : ∀ i, Y' i → X')
    (h : ∀ i y, e (f i y) = g i (d i y)) :
    (∀ x, ∃ i, x ∈ Set.range (f i)) ↔ ∀ x, ∃ i, x ∈ Set.range (g i) := by
  constructor
  · intro hf x
    obtain ⟨i, y, hy⟩ := hf (e.symm x)
    exact ⟨i, d i y, by rw [← h, hy, e.apply_symm_apply]⟩
  · intro hg x
    obtain ⟨i, y, hy⟩ := hg (e x)
    exact ⟨i, (d i).symm y, e.injective (by rw [h, Equiv.apply_symm_apply, hy])⟩

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    {I : Type*}

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] in
theorem lift_etale {B C : CommAlgCat.FiniteEtale.{0} A} (f : B ⟶ C) :
    (lift S f).IsFiniteEtale := by
  apply Pair.Hom.IsFiniteEtale.of_comp (Pair.finiteAlgebra.isFiniteEtale_algebraHom S B.obj).etale
  rw [lift_comp]
  exact Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _

variable {B : CommAlgCat.FiniteEtale.{0} A} {C : I → CommAlgCat.FiniteEtale.{0} A}

omit [IsStablyUniform A] in
theorem joint_support (f : ∀ i, B ⟶ C i) :
    (∀ y, ∃ i, y ∈ Set.range (lift S (f i)).spaComap) ↔
      ∀ z, ∃ i, z ∈ Set.range (PrimeSpectrum.comap (f i).hom.hom.toRingHom) := by
  have hr (i) : Set.range (lift S (f i)).spaComap =
      {y : spa (pair S B).plus | suppFun y.val ∈
        Set.range (PrimeSpectrum.comap (f i).hom.hom.toRingHom)} := by
    have h := lift_etale S (f i)
    rw [Pair.Hom.range_spaComap_of_finite h.finite h.isModuleTopology h.plus_eq]
    simp only [lift, Pair.finiteAlgebra.lift_toRingHom]
  constructor
  · intro h z
    obtain ⟨m, hm, hzm⟩ := Ideal.exists_le_maximal _ z.isPrime.ne_top
    obtain ⟨y, hy, he⟩ := exists_mem_spa_supp_eq_of_isMaximal (pair S B).plus
      (pair S B).isRingOfIntegralElements m
    obtain ⟨i, hi⟩ := h ⟨y, hy⟩
    rw [hr] at hi
    obtain ⟨q, hq⟩ := hi
    have hz : z ⤳ PrimeSpectrum.comap (f i).hom.hom.toRingHom q := by
      rw [hq, ← PrimeSpectrum.le_iff_specializes]
      rw [← PrimeSpectrum.asIdeal_le_asIdeal, suppFun_asIdeal]
      exact he.symm ▸ hzm
    have hflat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp (lift_etale S (f i)).etale).1
    rw [lift, Pair.finiteAlgebra.lift_toRingHom] at hflat
    obtain ⟨t, -, ht⟩ := hflat.generalizingMap_comap hz
    exact ⟨i, t, ht⟩
  · intro h y
    obtain ⟨i, hi⟩ := h (suppFun y.val)
    exact ⟨i, by rw [hr]; exact hi⟩

theorem joint_adic (f : ∀ i, B ⟶ C i) :
    (∀ y, ∃ i, y ∈ Set.range (adicMap S (f i)).left.hom.base) ↔
      ∀ z, ∃ i, z ∈ Set.range (PrimeSpectrum.comap (f i).hom.hom.toRingHom) := by
  refine Iff.trans ?_ (joint_support S f)
  refine joint_congr (ofPairHomeomorph _ (sheafy S B)).toEquiv
    (fun i ↦ (ofPairHomeomorph _ (sheafy S (C i))).toEquiv) _ _ ?_
  intro i y
  exact ofPairHomeomorph_comapOfPair_apply _ _ (lift S (f i)) y

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsStablyUniform A] in
theorem joint_scheme (f : ∀ i, B ⟶ C i) :
    (∀ y, ∃ i, y ∈ Set.range ((spec (.of A)).map (f i).op).hom.left) ↔
      ∀ z, ∃ i, z ∈ Set.range (PrimeSpectrum.comap (f i).hom.hom.toRingHom) := by
  let e (D : CommAlgCat.FiniteEtale.{0} A) :=
    (Over.forget _).mapIso (specObjObjIso (.of A) D)
  refine joint_congr (Scheme.homeoOfIso (e B)).toEquiv
    (fun i ↦ (Scheme.homeoOfIso (e (C i))).toEquiv) _ _ ?_
  intro i y
  have hw := congrArg Over.Hom.left (spec_map_hom_comp_specObjObjIso_hom (.of A) (f i))
  rw [Over.comp_left, Over.comp_left] at hw
  exact congrArg (fun a : ((spec (.of A)).obj (op (C i))).obj.left ⟶
      Spec (.of B.obj) ↦ a y) hw

def points : Covers S ⥤ Type where
  obj X := X.obj.left.obj
  map f := TypeCat.ofHom f.hom.left.hom.base
  map_id X := by ext y; exact PreAdicSpace.id_base_apply _ _
  map_comp f g := by ext y; exact PreAdicSpace.comp_base_apply _ _ _

theorem joint_over {X : Covers S} {Y : I → Covers S} (f : ∀ i, Y i ⟶ X) :
    (∀ y, ∃ i, y ∈ Set.range (f i).hom.left.hom.base) ↔
      ∀ z, ∃ i, z ∈ Set.range ((toScheme S).functor.map (f i)).hom.left := by
  let E := equivalence S
  let a (U : Covers S) := (E.inverse.obj U).unop
  let b (i) : a X ⟶ a (Y i) := (E.inverse.map (f i)).unop
  have h : (∀ y, ∃ i, y ∈ Set.range (f i).hom.left.hom.base) ↔
      ∀ z, ∃ i, z ∈ Set.range (adicMap S (b i)).left.hom.base := by
    let j := Functor.isoWhiskerRight E.counitIso.symm (points S)
    refine joint_congr (j.app X).toEquiv (fun i ↦ (j.app (Y i)).toEquiv) _ _ ?_
    intro i y
    exact (NatTrans.naturality_apply j.hom (f i) y)
  refine h.trans ((joint_adic S b).trans ?_)
  have hE : (toScheme S).functor = (equivalence S).inverse ⋙ spec (.of A) := by
    simp only [toScheme, Equivalence.trans_functor, Equivalence.symm_functor,
      finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
  rw [hE]
  exact (joint_scheme b).symm

variable [ConnectedSpace (Spec (.of A))]

/-- The covers for the geometric-fibre topology are precisely the
families jointly surjective on the actual underlying adic spaces. -/
theorem adic_cover_iff {X : Covers S} {Y : I → Covers S} (f : ∀ i, Y i ⟶ X) :
    Sieve.ofArrows Y f ∈ finiteSite S x X ↔
      ∀ y, ∃ i, y ∈ Set.range (f i).hom.left.hom.base := by
  rw [joint_over]
  have hs := iUnion_range_eq_univ_iff x (fun i ↦ (toScheme S).functor.map (f i))
  rw [Set.eq_univ_iff_forall] at hs
  simp only [Set.mem_iUnion] at hs
  rw [hs, FibreSite.covers]
  constructor
  · intro h u
    obtain ⟨V, g, ⟨_, b, _, ⟨i⟩, rfl⟩, v, rfl⟩ := h u
    exact ⟨i, (geometricFibre S x).map b v, by
      rw [Functor.map_comp, FintypeCat.comp_apply]; rfl⟩
  · intro h u
    obtain ⟨i, v, hv⟩ := h u
    exact ⟨_, f i, Sieve.ofArrows_mk _ _ i, v, hv⟩

end ScottishEighteen.Affinoid
end
