module

public import LocalPerfectoid.Shared.AdicFibreGauss
public import LocalPerfectoid.Shared.AdicFibreAtlas
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid

/-!
# Perfectoid completed fibres as adic spaces

The base change is along the actual morphism from a Huber pair to the completed
residue pair, retaining its valuation subring. The pullback condition below is
taken in the category of all adic spaces.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse CategoryTheory

set_option maxHeartbeats 1500000

section Definition

variable {R S : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsTateRing S] [CompleteSpace S] [T2Space S] {P : Pair R} {Q : Pair S}

/-- Perfectoid completed Huber-pair fibres above every point, without rank restriction. -/
def PerfectFibres (p : ℕ) (u : Pair.Hom P Q) : Prop :=
  ∀ x : spa P.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (a : Pair.Hom Q W) (j : Pair.Hom (residueFieldCompletionPair x.val) W),
      IsCompletedPushout u (residueFieldCompletionHom P x) a j ∧
      IsPerfectoidTateRing p E ∧ IsSheafyForEveryPresentation W.plus

theorem atlas_of_perfectoid (S : Pair R) (hS : IsSheafyForEveryPresentation S.plus)
    {p : ℕ} [hp : Fact p.Prime] (h : IsPerfectoidTateRing p R) :
    PerfectoidAtlas (ofPair S hS).obj := by
  obtain ⟨P,hP,_⟩ := hS.exists_compatible_isSheaf
  let e := PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation S hS P hP)
  intro x
  exact ⟨⊤, Set.mem_univ _, R, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, P, hP, ⟨p,hp.out,h⟩,
    ⟨PreAdicSpace.restrictTopIso _ ≪≫ e⟩⟩

/-- Fibre products over completed residue spaces in the category of adic spaces. -/
def AdicPerfectFibres (p : ℕ) (hP : IsSheafyForEveryPresentation P.plus)
    (hQ : IsSheafyForEveryPresentation Q.plus) (u : Pair.Hom P Q) : Prop :=
  ∀ x : spa P.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (a : Pair.Hom Q W) (j : Pair.Hom (residueFieldCompletionPair x.val) W)
      (hW : IsSheafyForEveryPresentation W.plus)
      (hH : IsSheafyForEveryPresentation (residueFieldCompletionPair x.val).plus),
      IsPerfectoidTateRing p E ∧ PerfectoidAtlas (ofPair W hW).obj ∧
      IsPullback (comapOfPair hQ hW a) (comapOfPair hH hW j)
        (comapOfPair hP hQ u) (comapOfPair hP hH (residueFieldCompletionHom P x))

theorem PerfectFibres.adic {p : ℕ} [Fact p.Prime] [CharP R p] [PerfectRing R p]
    {u : Pair.Hom P Q} (h : PerfectFibres p u)
    (hP : IsSheafyForEveryPresentation P.plus)
    (hQ : IsSheafyForEveryPresentation Q.plus) : AdicPerfectFibres p hP hQ u := by
  intro x
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  let _ := charP_of_map p (residueFieldCompletionMap x.val)
  let _ := perfect_residue_field p x.val
  obtain ⟨E,_,_,_,_,_,_,_,W,a,j,hpush,hperf,hW⟩ := h x
  have hH := (isSheafyRing_of_perfectRing
    (CharP.cast_eq_zero (residueFieldValuation x.val).Completion p)).isSheafyForEveryPresentation
      (residueFieldCompletionPair x.val).isRingOfIntegralElements
  exact ⟨E,_,_,_,_,_,_,_,W,a,j,hW,hH,hperf,atlas_of_perfectoid W hW hperf,
    isPullback_ofPair_of_isCompletedPushout hP hQ hH hW hpush⟩

end Definition

section Gauss

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [CharP F p] [CompleteSpace F] [IsUltrametricDist F]

theorem gauss_perfect_fibres (hp : Odd p) :
    letI := tate g (Base p)
    letI := tate g (Allowed p)
    letI := (poly g (Base p)).isClosed_topologicalClosure.completeSpace_coe
    letI := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
    PerfectFibres p (Pair.powerBoundedHom (i g p)
      (show Isometry (i g p) from Isometry.of_dist_eq (fun _ _ => rfl)).continuous) := by
  let _ := tate g (Base p)
  let _ := tate g (Allowed p)
  let _ := (poly g (Base p)).isClosed_topologicalClosure.completeSpace_coe
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have := base_perfect g p
  have : CharP (A g p) p :=
    ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
  let u := Pair.powerBoundedHom (i g p) (show Isometry (i g p) from Isometry.of_dist_eq (fun _ _ => rfl)).continuous
  intro x
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  let _ := charP_of_map p (residueFieldCompletionMap x.val)
  let _ := perfect_residue_field p x.val
  let f := residueFieldCompletionHom (Pair.powerBounded (A g p)) x
  have := IsAdicHom.of_isTateRing u.continuous_toRingHom
  have := IsAdicHom.of_isTateRing f.continuous_toRingHom
  obtain ⟨E,_,_,_,_,_,_,_,W,a,j,hpush,_⟩ := exists_isCompletedPushout u f
  have := IsTateRing.of_continuous j.continuous_toRingHom
  have hpE : PerfectRing E p :=
    gauss_perfect_pushout g hp (Pair.Hom.toRingHom_powerBoundedHom _ _) hpush
  have hp0 : (p : E) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (a.comp u).toRingHom
      (CharP.cast_eq_zero (A g p) p)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, W,a,j,hpush,?_,
    (isSheafyRing_of_perfectRing hp0).isSheafyForEveryPresentation W.isRingOfIntegralElements⟩
  rcases subsingleton_or_nontrivial E with he|he
  · exact isPerfectoidTateRing_of_subsingleton p E
  have : CharP E p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  exact IsPerfectoidTateRing.of_perfectRing

end Gauss

end
end LocalPerfectoid.Fibres
