module
public import LocalPerfectoid.Questions.Q25.DenseIntegral
public import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType

/-! # Finiteness over a Tate rational subdomain of a Huber pair -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization
open Topology UniformSpace

set_option maxHeartbeats 2500000

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- If the **new** base is Tate, the full preimage of a rational domain
by a finite morphism of general Huber pairs is finite over that domain. -/
theorem localized_finite (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
    (T : Finset A) (s : A) (L : Type) [CommRing L] [Algebra A L] [IsLocalization.Away s L]
    (d : HasDenominatorPower P T s L)
    (Q : PairOfDefinition B) (V : Pair B) (hQ : Q.ringOfDefinition ≤ V.plus)
    (φ : U.Hom V) (T' : Finset B)
    (M : Type) [CommRing M] [Algebra B M] [IsLocalization.Away (φ.toRingHom s) M]
    (e : HasDenominatorPower Q T' (φ.toRingHom s) M)
    (hT : ∀ t ∈ T, φ.toRingHom t ∈ T') (hf : φ.IsFinite)
    (hT' : ∀ t' ∈ T', ∃ t ∈ T, φ.toRingHom t = t')
    (hspan' : IsOpen (Ideal.span (insert (φ.toRingHom s) (T' : Set B)) : Set B)) :
    letI := P.locUniformSpace T s L d
    letI := P.isUniformAddGroup_locUniformSpace T s L d
    letI := P.isTopologicalRing_locUniformSpace T s L d
    letI := P.isHuberRing_completion_locTopology T s L d
    letI := Q.locUniformSpace T' (φ.toRingHom s) M e
    letI := Q.isUniformAddGroup_locUniformSpace T' (φ.toRingHom s) M e
    letI := Q.isTopologicalRing_locUniformSpace T' (φ.toRingHom s) M e
    letI := Q.isHuberRing_completion_locTopology T' (φ.toRingHom s) M e
    IsTateRing (Completion L) →
       (P.completionLocPairMap U hP T s L d Q V hQ φ T' (φ.toRingHom s) M e rfl hT).IsFinite := by
  let _ := P.locUniformSpace T s L d
  have _ := P.isUniformAddGroup_locUniformSpace T s L d
  have _ := P.isTopologicalRing_locUniformSpace T s L d
  have _ := P.isHuberRing_completion_locTopology T s L d
  let _ := Q.locUniformSpace T' (φ.toRingHom s) M e
  have _ := Q.isUniformAddGroup_locUniformSpace T' (φ.toRingHom s) M e
  have _ := Q.isTopologicalRing_locUniformSpace T' (φ.toRingHom s) M e
  have _ := Q.isHuberRing_completion_locTopology T' (φ.toRingHom s) M e
  intro htate
  let S := P.rationalLocalizationPair U hP T s L d
  let S' := Q.rationalLocalizationPair V hQ T' (φ.toRingHom s) M e
  let ψ := P.completionLocPairMap U hP T s L d Q V hQ φ T' (φ.toRingHom s) M e rfl hT
  let a := P.toCompletionLocHom U hP T s L d
  let b := Q.toCompletionLocHom V hQ T' (φ.toRingHom s) M e
  have hsquare : ψ.comp a = b.comp φ :=
    P.completionLocPairMap_comp_toCompletionLocHom U hP T s L d Q V hQ φ T' _ M e rfl hT
  have htop : ψ.IsTopologicallyFiniteType :=
    P.isTopologicallyFiniteType_completionLocPairMap U hP T s L d Q V hQ φ T' _ M e rfl hT
      hf.isTopologicallyFiniteType hspan'
  apply finite_dense htop
  let R := (integralClosure (S.plus.map ψ.toRingHom) (Completion M)).toSubring
  have hR : S.plus.map ψ.toRingHom ≤ R := fun x hx ↦
    isIntegral_algebraMap (R := S.plus.map ψ.toRingHom) (x := ⟨x, hx⟩)
  have hv : V.plus ≤ R.comap b.toRingHom := by
    rw [hf.plus_eq]
    apply Subring.integralClosure_subring_le_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply hR
    have he := congrArg Pair.Hom.toRingHom hsquare
    rw [Pair.Hom.toRingHom_comp,Pair.Hom.toRingHom_comp] at he
    exact ⟨_,a.map_mem_plus x hx,congrArg (fun m ↦ m x) he⟩
  have hbase : (Algebra.adjoin V.plus (Set.range fun y : ↥T' ↦
      (divBy (y : B) (φ.toRingHom s) : M))).toSubring ≤ R.comap Completion.coeRingHom := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro _ (⟨x,rfl⟩ | ⟨y,rfl⟩)
    · rw [SetLike.mem_coe,Subring.mem_comap,IsScalarTower.algebraMap_apply V.plus B M,
        Algebra.algebraMap_ofSubsemiring_apply]
      have hx := hv x.property
      dsimp only [b] at hx
      rw [Subring.mem_comap,toRingHom_toCompletionLocHom,toCompletionLoc_apply] at hx
      exact hx
    · rw [SetLike.mem_coe,Subring.mem_comap]
      obtain ⟨t,ht,he⟩ := hT' _ y.property
      dsimp only
      rw [← he]
      apply hR
      refine ⟨(divBy t s : L),?_,?_⟩
      · dsimp only [S]
        rw [rationalLocalizationPair_plus]
        exact P.divBy_mem_completedPlusSubring U.plus T s L d ht
      · dsimp only [ψ]
        rw [toRingHom_completionLocPairMap,completionLocMap_coe]
        exact congrArg (fun z : M ↦ (z : Completion M))
          (RingHom.awayMap_divBy (V := L) (W := M) φ.toRingHom s t)
  have hIC : (integralClosure ↥(Algebra.adjoin V.plus (Set.range fun y : ↥T' ↦
      (divBy (y : B) (φ.toRingHom s) : M))) M).toSubring ≤ R.comap Completion.coeRingHom :=
    Subring.integralClosure_le_iff.mpr fun a ↦ hbase a.property
  intro x hx
  change x ∈ S'.plus at hx
  dsimp only [S'] at hx
  rw [rationalLocalizationPair_plus,mem_completedPlusSubring_iff] at hx
  refine closure_mono ?_ hx
  rintro _ ⟨y,hy,rfl⟩
  exact hIC hy

end ScottishTwentyFive.Eventual.Descent
end
