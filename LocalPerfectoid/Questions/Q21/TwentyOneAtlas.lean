module
public import LocalPerfectoid.Questions.Q21.TwentyOneQuestion
public import LocalPerfectoid.Shared.AdicFibreAtlas

/-! # Problem 21. The obstruction excludes arbitrary perfectoid open charts

Only the putative open chart needs a perfectoid model. One can test the
resulting perfectness of sections on a smaller rational neighbourhood.
No sheaf condition on the ambient presentation is assumed.
-/

@[expose] public section
namespace ScottishBookQuestions
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum TauCeti.AdicSpace
  TauCeti.Huber.PairOfDefinition LocalPerfectoid.Fibres TopologicalSpace CategoryTheory Opposite
  UniformSpace

set_option maxHeartbeats 1500000
variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]

theorem ObstructedPoint.no_atlas (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (ho : ObstructedPoint R) (P : PairOfDefinition R)
    (hP : P.ringOfDefinition ≤ (Pair.powerBounded R).plus) :
    ¬ PerfectoidAtlas (presentationLimitPreAdicSpace P (Pair.powerBounded R).plus
      (Pair.powerBounded R).isRingOfIntegralElements.isPowerBounded_of_mem hP) := by
  let S := Pair.powerBounded R
  let X := presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  unfold ObstructedPoint at ho
  rw [← Pair.powerBounded_plus] at ho
  obtain ⟨x,hx⟩ := ho
  intro h
  obtain ⟨U,hU,hm⟩ := h x
  have h₀ := perfect_sections_of_model (p := p) _
    ((X.ofRestrict U.isOpenEmbedding).appTop.comp (sectionsEquiv S P hP).symm.toRingHom) hm
  obtain ⟨i,hi⟩ := exists_presentationIndex_mem (P := P) (Aplus := S.plus) (V := U) hU
  let q := i.pres
  let V := spaBasicOpen S.plus q.num q.den
  have h₁ := perfect_sections_of_restrict U h₀ V i.le_open
  change PerfectRing ((presentationLimitPresheaf P S.plus).obj (op V)).obj p at h₁
  rw [presentationLimitPresheaf_obj] at h₁
  let L := Localization.Away q.den
  let _ := P.locUniformSpace q.num q.den L q.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace q.num q.den L q.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace q.num q.den L q.hasDenominatorPower
  have _ := P.isTateRing_completion_locTopology_of_isTateRing q.num q.den L q.hasDenominatorPower
  have hb := S.isRingOfIntegralElements.isPowerBounded_of_mem
  let e := presentationLimitRationalIso S.plus hb q i.isOpen_span
  let f : presentationLimit (P := P) S.plus V →+* Completion L :=
    (eqToHom (completionLocObj_obj P q.num q.den L q.hasDenominatorPower)).val.comp e.hom.hom.val
  have hf : Function.Bijective f := bijective_presentationLimitRationalIso_hom S.plus hb q i.isOpen_span
  have : PerfectRing (Completion L) p := (RingEquiv.ofBijective f hf).toMulEquiv.perfectRing p
  let g := toCompletionLoc P q.num q.den L q.hasDenominatorPower
  have : IsPerfectoidTateRing p (Completion L) := by
    rcases subsingleton_or_nontrivial (Completion L) with h|h
    · exact isPerfectoidTateRing_of_subsingleton p _
    have : CharP (Completion L) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast g, CharP.cast_eq_zero R p, map_zero])
    exact isPerfectoidTateRing_iff_perfectRing.mpr inferInstance
  exact hx P q hi p _ g (RingHom.id _) continuous_id rfl

end ScottishBookQuestions
