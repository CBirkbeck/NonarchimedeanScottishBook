import LocalPerfectoid.Questions.Q02.BinomialCarry
import LocalPerfectoid.Questions.Q02.PerfectoidSpace
import LocalPerfectoid.Questions.Q02.TiltedDifference
import LocalPerfectoid.Questions.Q02.Challenge
import LocalPerfectoid.Shared.Solution
import LocalPerfectoid.Shared.ScottishBook
import LocalPerfectoid.Shared.StableDescent
import LocalPerfectoid.Shared.MixedResults
import LocalPerfectoid.Shared.AdicFibreAtlas
import LocalPerfectoid.Questions.Q02.MixedGluing
import LocalPerfectoid.Shared.MixedSpace
import LocalPerfectoid.Questions.Q02.LocalUniformity
import LocalPerfectoid.Questions.Q02.CechCriterion

/-!
# Problem 2: proofs of the cases

Each theorem below proves one case of `Challenge.lean`. The mathematics is in the
imported files; here we only match their conclusions with the statements.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open TauCeti.ValuationSpectrum TauCeti.AdicSpace

namespace ScottishBook.Question02

/-- In characteristic `p` the `p`-th roots on the members of the cover are unique,
so they glue. -/
theorem sheafyCharP : SheafyCharP := by
  intro p _ A _ _ _ _ _ _ _ _ S ⟨hS, h⟩
  refine isPerfectoidTateRing_iff_perfectRing.mpr
    (LocalPerfectoid.Fibres.perfect_of_atlas p S hS fun x ↦ ?_)
  obtain ⟨U, hU, hx⟩ := h x
  obtain ⟨B, r, u, a, i, c, s, t, W, hW, hB, ⟨e⟩⟩ := (PreAdicSpace.mem_propOpens_iff _).mp hU
  obtain ⟨P, hP, -⟩ := hW.exists_compatible_isSheaf
  exact ⟨U, hx, B, r, u, a, i, t, c, s, W, P, hP, ⟨p, Fact.out, hB⟩,
    ⟨e ≪≫ PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation W hW P hP)⟩⟩

/-- The gluing of a disc and an annulus along a circle, from `Sheafy.lean`. -/
theorem stablyUniformMixed : StablyUniformMixed := by
  intro p _
  obtain ⟨A, r, d, _, u, c, t, σ, hσ, _, _, hs, hsh, hplus, hn, hne, ⟨P⟩, hX⟩ :=
    negative_answer p
  refine ⟨A, r, d, u, c, t, σ, hσ, hs, hsh, hne, ⟨hplus, fun x ↦ ?_⟩, hn⟩
  let S := powerBoundedPair A
  let e := PreAdicSpace.isAdic.ι.mapIso
    (ofPairIsoOfPresentation S hplus P P.le_powerBoundedSubring)
  obtain ⟨U, hU, hx⟩ := (hX P).2.2 (e.hom.base x)
  obtain ⟨B, r', u', a, i, c', s, t', hB, W, hW, Q, hQ, ⟨k⟩⟩ :=
    (PreAdicSpace.mem_propOpens_iff _).mp hU
  refine ⟨(Opens.map e.hom.base).obj U, (PreAdicSpace.mem_propOpens_iff _).mpr ?_,
    Opens.mem_map.mpr hx⟩
  exact ⟨B, r', u', a, i, c', s, t', W, hW, hB,
    ⟨(PreAdicSpace.restrictIso e.symm U).symm ≪≫ k ≪≫
      (PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation W hW Q hQ)).symm⟩⟩

/-- The uniform example in characteristic `p`. -/
theorem uniformCharP : UniformCharP := by
  intro p _
  obtain ⟨A, r, d, ch, u, a, i, t, c, s, hu, hz, hn, hne, T, f, hT, hloc, hcov⟩ :=
    LocalPerfectoid.solution p Fact.out
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨hns, hnst⟩ := LocalPerfectoid.not_sheaf_and_not_stably_uniform
    p Fact.out P hz T f hT hloc hcov
  exact ⟨A, r, d, ch, u, a, i, t, c, s, hu, hne, ⟨8, T, f, hT, hloc, hcov⟩, hn,
    fun h ↦ hns (isSheaf_presentationLimitPresheaf_of_isSheafyRing P
      (isRingOfIntegralElements_powerBoundedSubring A) P.le_powerBoundedSubring h), hnst⟩

/-- The uniform example over `ℂ_p`. -/
theorem uniformMixed : UniformMixed := by
  intro p _
  obtain ⟨F, _, _, _, _, A, M, σ, hσ, hK, h⟩ :=
    LocalPerfectoid.Sparse.exists_mixed_perfectoid_comparisons p ℂ_[p]
      (LocalPerfectoid.ScottishBook.norm_p_Complex_lt_one p)
  have := A.tate M.param
  have := A.complete
  let j := σ.codRestrict A.ring (fun a ↦ A.scalar_mem (hK a))
  have hj : Isometry j := Isometry.of_dist_eq fun a b ↦ hσ.dist_eq a b
  let e := (Fintype.equivFinOfCardEq LocalPerfectoid.Sparse.CoverData.card_index).symm
  have hs : ¬ IsSheafyRing A.ring := by
    intro hS
    obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A.ring)
    exact LocalPerfectoid.ScottishBook.mixed_not_sheaf M P
      (isSheaf_presentationLimitPresheaf_of_isSheafyRing P
        (isRingOfIntegralElements_powerBoundedSubring A.ring) P.le_powerBoundedSubring hS)
  refine ⟨A.ring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    j, hj, A.uniform M.param, ?_,
    ⟨8, fun i ↦ (M.data.chart (e i)).nums, fun i ↦ (M.data.chart (e i)).den,
      fun i ↦ (M.data.chart (e i)).span, fun P i ↦
        ⟨(M.data.chart (e i)).hden P, M.perfectoid_charts h P (e i)⟩, ?_⟩,
    M.not_any_prime, hs, fun _ ↦ hs isSheafyRing_of_isStablyUniform⟩
  · exact Set.ne_empty_iff_nonempty.mp fun he ↦
      (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial A.ring))
        ((spa_eq_empty_iff_subsingleton _
          (isRingOfIntegralElements_powerBoundedSubring A.ring)).mp he)
  · exact M.cover.trans (e.surjective.iUnion_comp fun i ↦
      rationalSubset (powerBoundedSubring A.ring) (M.data.chart i).nums (M.data.chart i).den).symm

/-- Kedlaya–Liu, *Relative p-adic Hodge theory: foundations*, Remark 2.8.11. -/
theorem sheafyIffStablyUniform : SheafyIffStablyUniform := by
  intro p _ A _ _ _ _ _ _ _ S ⟨n, T, s, hT, hloc, hcov⟩
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le
    S.isRingOfIntegralElements.isOpen
  have key := LocalPerfectoid.ScottishBook.sheafy_iff_stably_uniform_of_perfectoid_rational_cover
    p P S.plus S.isRingOfIntegralElements hP T s (fun i ↦ by simp [hT i]) (hloc P) hcov
  refine ⟨fun h ↦ key.mp (h.isSheaf P hP), fun h ↦ ?_⟩
  have : IsStablyUniform A := h
  exact isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements

/-- All cases of Problem 2. -/
theorem solution : Statement :=
  ⟨sheafyCharP, stablyUniformMixed, uniformCharP, uniformMixed, sheafyIffStablyUniform⟩

end ScottishBook.Question02
end
