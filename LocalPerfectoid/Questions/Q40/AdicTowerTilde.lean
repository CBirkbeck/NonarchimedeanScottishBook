module

public import LocalPerfectoid.Questions.Q40.AdicTowerColimit

/-!
# Perfectoid tilde-limits of identity towers

We specialize the two tilde-limit conditions to X ← X ← ⋯ with identity
transitions. The inverse limit of the underlying spaces is the subspace of
compatible sequences in the product. For the dense image condition we allow
arbitrary complete Tate affinoid charts and take sections from all levels
and all factoring affinoid opens. An identity transition is automatically
quasi-compact and quasi-separated.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
  LocalPerfectoid.Fibres CategoryTheory TopologicalSpace Opposite

set_option maxHeartbeats 1500000

/-- The space of compatible sequences with its subspace topology. -/
abbrev limitPoints (X : Type) [TopologicalSpace X] := {s : ℕ → X // ∀ n, s (n+1) = s n}

def diagonal (X : Type) [TopologicalSpace X] : X ≃ₜ limitPoints X where
  toFun x := ⟨fun _ => x,fun _ => rfl⟩
  invFun s := s.val 0
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext n
    change s.val 0 = s.val n
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (s.property n).symm
  continuous_toFun := (continuous_pi fun _ => continuous_id).subtype_mk _
  continuous_invFun := (continuous_apply _).comp continuous_subtypeVal

variable {Z X : AdicSpace.{0}} (π : ℕ → (Z ⟶ X))
  (hc : ∀ n, π (n+1) ≫ 𝟙 X = π n)

include hc in
theorem projection_eq (n : ℕ) : π n = π 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Category.comp_id _).symm.trans ((hc n).trans ih)

def pointMap (z : Z.obj) : limitPoints X.obj :=
  ⟨fun n => (π n).hom.base z,fun n => by
    exact congrArg (fun f : Z ⟶ X => f.hom.base z) ((projection_eq π hc (n+1)).trans
      (projection_eq π hc n).symm)⟩

theorem homeo_zero (ht : IsHomeomorph (pointMap π hc)) :
    IsHomeomorph (π 0).hom.base :=
  (diagonal X.obj).symm.isHomeomorph.comp ht

/-- For a chart on the candidate limit, take the image of the ring colimit
over all stages and factoring affinoid opens. -/
def approximation {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    (i : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ Z.obj) :
    Subring R :=
  Subring.closure (⋃ n, fromAffinoids S Q hQ (i ≫ (π n).hom))

/-- A perfectoid tilde-limit of the identity tower, in adic spaces. -/
def HasPerfectoidIdentityLimit (X : AdicSpace.{0}) : Prop :=
  ∃ (Z : AdicSpace.{0}) (π : ℕ → (Z ⟶ X)) (hc : ∀ n, π (n+1) ≫ 𝟙 X = π n),
    PerfectoidAtlas Z.obj ∧ IsHomeomorph (pointMap π hc) ∧
    ∀ z : Z.obj, ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
      (_ : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
        (presentationLimitPresheaf Q S.plus))
      (W : Opens Z.obj)
      (e : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ≅
        Z.obj.restrict W.isOpenEmbedding),
      z ∈ W ∧ Dense (approximation π S Q hQ (e.hom ≫ Z.obj.ofRestrict W.isOpenEmbedding) : Set R)

theorem localPull_top {X Y : PreAdicSpace.{0}} (f : Y ⟶ X)
    (s : X.toRingPresheafedSpace.presheaf.obj (op ⊤)) :
    localPull f ⊤ (fun _ => trivial) s = f.appTop s := by
  unfold localPull
  change ((PreAdicSpace.toRingPresheafedSpaceHom f.toHom).c.app (op ⊤) ≫
    Y.toRingPresheafedSpace.presheaf.map (𝟙 (op ⊤))) s = _
  erw [CategoryTheory.Functor.map_id,Category.comp_id]
  rw [PreAdicSpace.Hom.appTop_def,AlgebraicGeometry.PresheafedSpace.Γ_map]
  rfl

/-- A perfectoid affinoid is itself a perfectoid tilde-limit of its identity tower. -/
theorem limit_of_affinoid {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (hs : IsSheafyForEveryPresentation S.plus)
    (h : PerfectoidAtlas (ofPair S hs).obj) :
    HasPerfectoidIdentityLimit (ofPair S hs) := by
  let X := ofPair S hs
  let Q := hs.exists_compatible_isSheaf.choose
  let hQ := hs.exists_compatible_isSheaf.choose_spec.1
  let u : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ≅ X.obj :=
    (PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation S hs Q hQ)).symm
  refine ⟨X,fun _ => 𝟙 X,fun _ => Category.comp_id _,h,(diagonal X.obj).isHomeomorph,?_⟩
  intro z
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,S,Q,hQ,hs.exists_compatible_isSheaf.choose_spec.2,
    ⊤,u ≪≫ (PreAdicSpace.restrictTopIso X.obj).symm,trivial,?_⟩
  apply dense_univ.mono
  intro r _
  apply Subring.subset_closure
  refine Set.mem_iUnion.mpr ⟨0,?_⟩
  have he : (PreAdicSpace.restrictTopIso X.obj).symm.hom ≫
      X.obj.ofRestrict (⊤ : Opens X.obj).isOpenEmbedding = 𝟙 X.obj :=
    by rw [← PreAdicSpace.restrictTopIso_hom]; exact (PreAdicSpace.restrictTopIso X.obj).inv_hom_id
  change r ∈ fromAffinoids S Q hQ (((u.hom ≫ (PreAdicSpace.restrictTopIso X.obj).symm.hom) ≫
    X.obj.ofRestrict (⊤ : Opens X.obj).isOpenEmbedding) ≫ 𝟙 X.obj)
  erw [Category.assoc u.hom,he,Category.comp_id,Category.comp_id]
  have htop := PreAdicSpace.isAffinoid.prop_of_iso (PreAdicSpace.restrictTopIso X.obj).symm
    (isAffinoid_ofPair S hs)
  let e := sectionsEquiv S Q hQ
  refine ⟨⊤,htop,fun _ => trivial,u.inv.appTop (e.symm r),?_⟩
  erw [localPull_top,← RingHom.comp_apply u.hom.appTop u.inv.appTop,← PreAdicSpace.Hom.appTop_comp,
    u.hom_inv_id,PreAdicSpace.Hom.appTop_id,RingHom.id_apply]
  exact e.apply_symm_apply _
  infer_instance

end
end LocalPerfectoid.ScottishBook.Tower
