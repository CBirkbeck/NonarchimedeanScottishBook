module
public import LocalPerfectoid.Questions.Q18.Galois
public import LocalPerfectoid.Questions.Q18.Analytic
public import LocalPerfectoid.Questions.Q09.TateAscent
public import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale

/-! # The natural topology on the algebraic monodromy tower -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Matrix
open CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory TauCeti.FiniteEtaleScheme
open scoped FintypeCatDiscrete

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))] {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]

scoped instance topology (i : ℕ) : UniformSpace (Ring x ρ hc i) :=
  let _ := moduleTopology A (Ring x ρ hc i)
  let _ := IsModuleTopology.isTopologicalAddGroup A (Ring x ρ hc i)
  IsTopologicalAddGroup.rightUniformSpace (Ring x ρ hc i)

scoped instance module (i : ℕ) : IsModuleTopology A (Ring x ρ hc i) := ⟨rfl⟩

scoped instance topRing (i : ℕ) : IsTopologicalRing (Ring x ρ hc i) :=
  IsModuleTopology.isTopologicalRing A _

scoped instance uniformGroup (i : ℕ) : IsUniformAddGroup (Ring x ρ hc i) := by
  let _ := moduleTopology A (Ring x ρ hc i)
  let _ := IsModuleTopology.isTopologicalAddGroup A (Ring x ρ hc i)
  exact isUniformAddGroup_of_addCommGroup

scoped instance tate (i : ℕ) : IsTateRing (Ring x ρ hc i) :=
  IsTateRing.of_isModuleTopology (A := A)

omit [IsTateRing A] in
theorem complete (i : ℕ) :
    CompleteSpace (Ring x ρ hc i) ∧ T2Space (Ring x ρ hc i) := by
  have : Module.FinitePresentation A (Ring x ρ hc i) :=
    Module.FinitePresentation.of_finite_of_finitePresentation A _
  have : Module.Projective A (Ring x ρ hc i) := Module.Flat.projective_of_finitePresentation
  exact (isNaturallyComplete_iff (A := A) (M := Ring x ρ hc i)).mp
    IsNaturallyComplete.of_projective

scoped instance comp (i : ℕ) : CompleteSpace (Ring x ρ hc i) := (complete x ρ hc i).1
scoped instance t2 (i : ℕ) : T2Space (Ring x ρ hc i) := (complete x ρ hc i).2

scoped instance uniform [IsUniform A] (i : ℕ) : IsUniform (Ring x ρ hc i) :=
  IsUniform.of_isModuleTopology_of_etale (A := A)

scoped instance stable [IsStablyUniform A] (i : ℕ) : IsStablyUniform (Ring x ρ hc i) :=
  ScottishNine.stablyUniform_finite_etale_complete (A := A)

abbrev pair (S : Pair A) (i : ℕ) : Pair (Ring x ρ hc i) :=
  S.finiteAlgebra (Ring x ρ hc i)

def pairMap (S : Pair A) (i j : ℕ) (h : i ≤ j) :
    (pair x ρ hc S i).Hom (pair x ρ hc S j) :=
  Pair.finiteAlgebra.lift (Pair.finiteAlgebra.algebraHom S (Ring x ρ hc j))
    (Pair.finiteAlgebra.algebraHom_toRingHom _ _) (restriction x ρ hc i j h).hom.hom

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem pairMap_ring (S : Pair A) (i j : ℕ) (h : i ≤ j) :
    (pairMap x ρ hc S i j h).toRingHom = map x ρ hc i j h := by
  unfold pairMap map
  rw [Pair.finiteAlgebra.lift_toRingHom]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem pairMap_etale (S : Pair A) (i j : ℕ) (h : i ≤ j) :
    (pairMap x ρ hc S i j h).IsFiniteEtale := by
  apply Pair.Hom.IsFiniteEtale.of_comp
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom S (Ring x ρ hc i)).etale
  unfold pairMap
  rw [Pair.finiteAlgebra.lift_comp_algebraHom]
  exact Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem embedding (i j : ℕ) (h : i ≤ j) : IsEmbedding (map x ρ hc i j h) := by
  let f := map x ρ hc i j h
  let := f.toAlgebra
  obtain ⟨hf, he, hff⟩ := finite_etale x ρ hc i j h
  have : Module.FinitePresentation (Ring x ρ hc i) (Ring x ρ hc j) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective (Ring x ρ hc i) (Ring x ρ hc j) :=
    Module.Flat.projective_of_finitePresentation
  let S : Pair A := ⟨_, isRingOfIntegralElements_powerBoundedSubring A⟩
  have hm : IsModuleTopology (Ring x ρ hc i) (Ring x ρ hc j) := by
    have hm := (pairMap_etale x ρ hc S i j h).isModuleTopology
    rw [pairMap_ring] at hm
    exact hm
  obtain ⟨r, hr⟩ := ScottishNine.linear_splitting (Ring x ρ hc i) (Ring x ρ hc j)
  have hl : Function.LeftInverse r f := by
    intro a
    change r (algebraMap (Ring x ρ hc i) (Ring x ρ hc j) a) = a
    rw [← mul_one (algebraMap _ _ a), ← Algebra.smul_def, r.map_smul, hr, smul_eq_mul, mul_one]
  exact IsEmbedding.of_leftInverse hl (IsModuleTopology.continuous_of_linearMap r)
    (continuous_algebraMap (Ring x ρ hc i) (Ring x ρ hc j))

omit [IsTopologicalRing A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] in
theorem faithful_base (i : ℕ) : Module.FaithfullyFlat A (Ring x ρ hc i) := by
  let Y := (spec (.of A)).obj (op (cover x ρ hc i))
  have hf : Nonempty ((fiber x).obj Y) := by
    have h : Nonempty (((equiv x).functor.obj (op (cover x ρ hc i))).obj.V) :=
      ⟨(frameIso x ρ hc i).inv.hom.hom (1 : BasisSet p d i)⟩
    simp only [equiv, Equivalence.trans_functor,
      finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor] at h
    exact h
  obtain ⟨z⟩ := (nonempty_fiber_obj_iff_nonempty x Y).mp hf
  have hC : IsClopen (Set.range Y.obj.hom) :=
    ⟨Y.obj.hom.isClosedMap.isClosed_range, Y.obj.hom.isOpenMap.isOpen_range⟩
  have hs : Function.Surjective Y.obj.hom := Set.range_eq_univ.mp (hC.eq_univ ⟨_, z, rfl⟩)
  let e := specObjObjIso (.of A) (cover x ρ hc i)
  have hw : e.hom.left ≫ Spec.algebraMap A (Ring x ρ hc i) = Y.obj.hom := Over.w e.hom
  rw [← hw] at hs
  apply Module.FaithfullyFlat.of_comap_surjective
  intro y
  obtain ⟨u, hu⟩ := hs y
  exact ⟨e.hom.left u, hu⟩

section Stable
variable [IsStablyUniform A]

theorem sheafy (S : Pair A) (i : ℕ) :
    IsSheafyForEveryPresentation (pair x ρ hc S i).plus :=
  isSheafyForEveryPresentation_of_isStablyUniform (pair x ρ hc S i).isRingOfIntegralElements

/-- Finite étale transitions between the actual adic spaces with integral
closures of the specified plus ring. -/
theorem adic_etale (S : Pair A) (i j : ℕ) (h : i ≤ j) :
    AdicSpace.IsFiniteEtale (AdicSpace.comapOfPair (sheafy x ρ hc S i)
      (sheafy x ρ hc S j) (pairMap x ρ hc S i j h)) :=
  AdicSpace.isFiniteEtale_comapOfPair _ _ _ (pairMap_etale x ρ hc S i j h)

/-- Surjectivity on the underlying spaces of the finite adic stages. -/
theorem adic_surjective (S : Pair A) (i j : ℕ) (h : i ≤ j) :
    Function.Surjective (AdicSpace.comapOfPair (sheafy x ρ hc S i)
      (sheafy x ρ hc S j) (pairMap x ρ hc S i j h)).hom.base := by
  have hff : (pairMap x ρ hc S i j h).toRingHom.FaithfullyFlat := by
    rw [pairMap_ring]
    exact (finite_etale x ρ hc i j h).2.2
  let e := AdicSpace.ofPairHomeomorph _ (sheafy x ρ hc S i)
  let e' := AdicSpace.ofPairHomeomorph _ (sheafy x ρ hc S j)
  intro y
  obtain ⟨z, hz⟩ := (pairMap_etale x ρ hc S i j h).surjective_spaComap hff (e y)
  refine ⟨e'.symm z, e.injective ?_⟩
  unfold e e'
  rw [AdicSpace.ofPairHomeomorph_comapOfPair_apply, Homeomorph.apply_symm_apply]
  exact hz

/-- Every frame space is finite étale over the starting adic space. -/
theorem adic_etale_base (S : Pair A) (i : ℕ) :
    AdicSpace.IsFiniteEtale (AdicSpace.comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)
      (sheafy x ρ hc S i) (Pair.finiteAlgebra.algebraHom S (Ring x ρ hc i))) :=
  AdicSpace.isFiniteEtale_comapOfPair _ _ _ (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _)

theorem adic_surjective_base (S : Pair A) (i : ℕ) :
    Function.Surjective (AdicSpace.comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)
      (sheafy x ρ hc S i) (Pair.finiteAlgebra.algebraHom S (Ring x ρ hc i))).hom.base := by
  let φ := Pair.finiteAlgebra.algebraHom S (Ring x ρ hc i)
  have hff : φ.toRingHom.FaithfullyFlat := by
    rw [show φ.toRingHom = _ from Pair.finiteAlgebra.algebraHom_toRingHom S (Ring x ρ hc i),
      RingHom.faithfullyFlat_algebraMap_iff]
    exact faithful_base x ρ hc i
  let e := AdicSpace.ofPairHomeomorph S
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)
  let e' := AdicSpace.ofPairHomeomorph _ (sheafy x ρ hc S i)
  intro y
  obtain ⟨z, hz⟩ :=
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom S (Ring x ρ hc i)).surjective_spaComap hff (e y)
  refine ⟨e'.symm z, e.injective ?_⟩
  unfold e e'
  rw [AdicSpace.ofPairHomeomorph_comapOfPair_apply, Homeomorph.apply_symm_apply]
  exact hz

end Stable

variable {π : A} (hπ : IsPseudoUniformizer π)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsTateRing A] [IsTopologicalRing A] in
include hπ in
theorem baseunit : IsPseudoUniformizer (algebraMap A (Ring x ρ hc 0) π) :=
  hπ.map (continuous_algebraMap A _)

/-- The separated completion of the ring colimit of the frame algebras, with
the topology defined by the union of the rings of power-bounded elements. -/
abbrev Total :=
  Analytic.Limit (map x ρ hc) (embedding x ρ hc) (baseunit x ρ hc hπ)

/-- For a continuous representation the trace criterion can be tested
on the finite frame algebras, with no given analytic tower or limit. -/
theorem perfectoid_iff [IsUniform A] (hp : IsUnit (p : A) ∨ (p : A) = 0) :
    IsPerfectoidTateRing p (Total x ρ hc hπ) ↔
      TraceCriterion p (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc) := by
  apply Analytic.perfectoid_iff
  rw [← map_natCast (algebraMap A (Ring x ρ hc 0))]
  exact hp.imp (fun h ↦ h.map _) (fun h ↦ by rw [h, map_zero])

end ScottishEighteen.Frames
end
