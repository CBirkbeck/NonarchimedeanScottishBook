import Lean
import LocalPerfectoid

/-!
Fail on any non-standard transitive axiom used by a declaration from a project
module. Modules are selected by origin, independently of declaration names.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for mn in env.header.moduleNames, md in env.header.moduleData do
    if (`LocalPerfectoid).isPrefixOf mn then
      modules := modules + 1
      for c in md.constants do
        decls := decls + 1
        if c.isTheorem then thms := thms + 1
        if c.isAxiom then throwError "Axiom declared in {mn}: {c.name}"
        for a in ← collectAxioms c.name do
          unless allowed.contains a do
            throwError "Unexpected axiom {a} in {c.name} from {mn}"
  if thms == 0 then throwError "No project theorems were checked"
  logInfo m!"Checked {decls} declarations ({thms} theorem declarations, including generated ones) across {modules} project modules."
  logInfo "All transitive axioms belong to {propext, Classical.choice, Quot.sound}."

#print axioms LocalPerfectoid.Sparse.exists_scalar_field
#print axioms LocalPerfectoid.Sparse.exists_model
#print axioms LocalPerfectoid.Sparse.Coords.no_root
#print axioms LocalPerfectoid.Sparse.Coords.Model.perfectoid_innerP
#print axioms LocalPerfectoid.Sparse.Coords.Model.perfectoid_innerQ
#print axioms LocalPerfectoid.Sparse.Coords.Model.perfectoid_outer
#print axioms LocalPerfectoid.Sparse.CoverData.cover
#print axioms LocalPerfectoid.exists_uniform_locally_perfectoid_not_perfectoid
#print axioms LocalPerfectoid.counterexample
#print axioms LocalPerfectoid.solution
#print axioms LocalPerfectoid.solution_two

-- Require the expected closed propositions, not just the absence of extra axioms.
example : ∀ p : ℕ, p.Prime → LocalPerfectoid.Statement p := LocalPerfectoid.solution
example : LocalPerfectoid.Statement 2 := LocalPerfectoid.solution_two

#print axioms LocalPerfectoid.not_sheaf_and_not_stably_uniform
#print axioms LocalPerfectoid.ScottishBook.model_of_ratLoc
#print axioms LocalPerfectoid.ScottishBook.uniform_counterexample
#print axioms LocalPerfectoid.ScottishBook.uniform_counterexample_two
open LocalPerfectoid.ScottishBook in
example : ∀ p : ℕ, p.Prime → UniformCounterexample p := uniform_counterexample
open LocalPerfectoid.ScottishBook in
example : UniformCounterexample 2 := uniform_counterexample_two

#print axioms LocalPerfectoid.ScottishBook.problem28
#print axioms LocalPerfectoid.ScottishBook.problem28_two
open LocalPerfectoid.ScottishBook in
example : ∀ p : ℕ, p.Prime → StrictVanishing p := problem28
open LocalPerfectoid.ScottishBook in
example : StrictVanishing 2 := problem28_two

-- Extended verification
#print axioms LocalPerfectoid.ScottishBook.problem2_sheafy
#print axioms LocalPerfectoid.ScottishBook.problem2_stably_uniform
#print axioms LocalPerfectoid.ScottishBook.problem22_charP
#print axioms LocalPerfectoid.ScottishBook.problem22_reflect
#print axioms LocalPerfectoid.ScottishBook.finite_iff_familyDensity
#print axioms LocalPerfectoid.ScottishBook.finite_iff_denseRange_familyTensor
#print axioms LocalPerfectoid.ScottishBook.finite_iff_denseRange_extension
#print axioms LocalPerfectoid.ScottishBook.familyRing_root
#print axioms LocalPerfectoid.ScottishBook.familyRing_decompose
#print axioms LocalPerfectoid.ScottishBook.sharpCarry
#print axioms LocalPerfectoid.ScottishBook.sharpDigit
#print axioms LocalPerfectoid.ScottishBook.lift_on_closure
#print axioms LocalPerfectoid.ScottishBook.lift_after_clearing
#print axioms LocalPerfectoid.ScottishBook.perfectoid_of_continuous_retract
#print axioms LocalPerfectoid.ScottishBook.perfectoid_chart_of_factor
#print axioms LocalPerfectoid.ScottishBook.problem34_finite_algebraic
#print axioms LocalPerfectoid.ScottishBook.problem34_finite_reduced
#print axioms LocalPerfectoid.ScottishBook.Translation.Shifts.eventually_exact_closed
#print axioms LocalPerfectoid.ScottishBook.Translation.Coordinates.finite_leaders
#print axioms LocalPerfectoid.ScottishBook.Translation.uniform_neumann
#print axioms LocalPerfectoid.ScottishBook.Translation.translate_then_evaluate
#print axioms LocalPerfectoid.ScottishBook.Translation.descend_primitives
#print axioms LocalPerfectoid.ScottishBook.Translation.laurent_quotient_exact
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Disc.not_stablyUniform_of_continuous_lifts
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Disc.not_stablyUniform
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Disc.uniform_of_integral
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Disc.complete_of_integral
#print axioms LocalPerfectoid.ScottishBook.Tower.eventually_constant_fibres
#print axioms LocalPerfectoid.ScottishBook.Tower.lift_unique
#print axioms LocalPerfectoid.ScottishBook.Tower.no_clopen_stable_atlas
#print axioms LocalPerfectoid.ScottishBook.Tower.bounded_factorisation_levels
#print axioms LocalPerfectoid.ScottishBook.Tower.not_dense_at_poles
#print axioms LocalPerfectoid.Mixed.mixed_roots
#print axioms LocalPerfectoid.Sparse.mixed_sparse_cover
#print axioms LocalPerfectoid.Sparse.Coords.MixedModel.factors
#print axioms LocalPerfectoid.Sparse.Coords.MixedModel.perfectoid_charts_of_comparison
#print axioms LocalPerfectoid.Fibres.gauss_example
#print axioms LocalPerfectoid.Fibres.gauss_example_three
#print axioms LocalPerfectoid.Fibres.origin_ext
#print axioms LocalPerfectoid.Fibres.away_ext
#print axioms LocalPerfectoid.Fibres.recover_root
#print axioms LocalPerfectoid.Fibres.perfect_residue
#print axioms LocalPerfectoid.ScottishBook.problem22
#print axioms LocalPerfectoid.Sparse.exists_mixed_perfectoid_comparisons
#print axioms LocalPerfectoid.ScottishBook.problem28_over
#print axioms LocalPerfectoid.ScottishBook.problem28_Cp
#print axioms LocalPerfectoid.ScottishBook.problem28_C2
#print axioms LocalPerfectoid.ScottishBook.Step.many
#print axioms LocalPerfectoid.ScottishBook.problem2_mixed
#print axioms LocalPerfectoid.ScottishBook.problem2_mixed_over
#print axioms LocalPerfectoid.ScottishBook.problem2_C2

open LocalPerfectoid.ScottishBook in
example (p : ℕ) [Fact p.Prime] : MixedCounterexampleOver p ℂ_[p] := problem2_mixed p
open LocalPerfectoid.ScottishBook in
example : MixedCounterexampleOver 2 ℂ_[2] := problem2_C2
#print axioms LocalPerfectoid.ScottishBook.Step.approximate
#print axioms LocalPerfectoid.ScottishBook.Step.rational
#print axioms LocalPerfectoid.ScottishBook.Step.stable
#print axioms LocalPerfectoid.ScottishBook.problem2_mixed_geometric
#print axioms LocalPerfectoid.ScottishBook.problem2_geometric_C2
#print axioms LocalPerfectoid.ScottishBook.problem28_stable_Cp
#print axioms LocalPerfectoid.ScottishBook.problem28_stable_C2
-- The geometric statement uses actual restrictions of pre-adic spaces.
#print axioms LocalPerfectoid.ScottishBook.problem4
#print axioms LocalPerfectoid.ScottishBook.problem4_three
#print axioms LocalPerfectoid.ScottishBook.problem6_and_21
#print axioms LocalPerfectoid.ScottishBook.problem6_and_21_three
#print axioms LocalPerfectoid.ScottishBook.NoPerfectoidSplitting.no_banach_split
#print axioms LocalPerfectoid.Fibres.problem34
#print axioms LocalPerfectoid.Fibres.problem34_three
#print axioms LocalPerfectoid.ScottishBook.Tower.problem40
#print axioms LocalPerfectoid.ScottishBook.Tower.problem40_three
open LocalPerfectoid.ScottishBook in
example : DensePerfectoidOpen 3 := problem4_three
open LocalPerfectoid.ScottishBook in
example : StableFieldExample.{0} 3 := problem6_and_21_three
open LocalPerfectoid.Fibres in
example : FibreCounterexample 3 := problem34_three
open LocalPerfectoid.ScottishBook.Tower in
example : IdentityTowerCounterexample 3 := problem40_three
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Disc.complexCurves_obstruction
#print axioms LocalPerfectoid.ScottishBook.Obstruction.rankPreserving_of_residueIsos
#print axioms LocalPerfectoid.ScottishBook.Obstruction.Branch.schwarz
#print axioms LocalPerfectoid.ScottishBook.problem35_of_discs
#print axioms LocalPerfectoid.ScottishBook.problem35
open LocalPerfectoid.ScottishBook in
example : NoStableReplacement.{0} := problem35
#print axioms LocalPerfectoid.PerfectPoly.perfectoid
#print axioms LocalPerfectoid.ScottishBook.Summand.stablyUniform
#print axioms LocalPerfectoid.ScottishBook.RationalExponents.exists_splitting
#print axioms LocalPerfectoid.ScottishBook.problem32_disc
#print axioms LocalPerfectoid.ScottishBook.problem32_polydisc
#print axioms LocalPerfectoid.ScottishBook.problem32_disc_all
#print axioms LocalPerfectoid.ScottishBook.problem32_polydisc_all
#print axioms LocalPerfectoid.ScottishBook.problem32_gauss_all
#print axioms LocalPerfectoid.ScottishBook.problem32_semistable
#print axioms LocalPerfectoid.ScottishBook.problem32_chart
#print axioms LocalPerfectoid.ScottishBook.problem32_squarefree
#print axioms LocalPerfectoid.ScottishBook.problem32_field
#print axioms LocalPerfectoid.ScottishBook.problem32_noetherian
-- Arbitrary characteristic for the full unit polydisc and field case.
#print axioms LocalPerfectoid.ScottishBook.problem2_mixed_obstruction_over
#print axioms LocalPerfectoid.ScottishBook.problem2_mixed_obstruction
#print axioms LocalPerfectoid.ScottishBook.problem2_obstruction_C2
#print axioms LocalPerfectoid.ScottishBook.problem21_powers
#print axioms LocalPerfectoid.ScottishBook.problem21_fixed_precision
#print axioms LocalPerfectoid.ScottishBook.problem21_ring
#print axioms LocalPerfectoid.ScottishBook.problem21_space
open LocalPerfectoid.ScottishBook in
example : MixedObstructionOver 2 ℂ_[2] := problem2_obstruction_C2
#print axioms LocalPerfectoid.ScottishBook.problem34_finite_completed_reduced
#print axioms LocalPerfectoid.ScottishBook.problem34_finite
#print axioms LocalPerfectoid.ScottishBook.problem34_finite_space
#print axioms LocalPerfectoid.ScottishBook.problem34_nonfinite
#print axioms LocalPerfectoid.ScottishBook.problem34_nonfinite_three
#print axioms LocalPerfectoid.ScottishBook.Tower.approximation_eq_colimit_image
open LocalPerfectoid.ScottishBook in
example : NonfiniteFibreCounterexample 3 := problem34_nonfinite_three
#print axioms LocalPerfectoid.ScottishBook.problem32_rational
#print axioms LocalPerfectoid.ScottishBook.SplitNil.localize
#print axioms LocalPerfectoid.ScottishBook.SplitNil.sheafy
#print axioms LocalPerfectoid.ScottishBook.SplitNil.exists_tensor
#print axioms LocalPerfectoid.ScottishBook.SplitNil.base_change_sheafy
#print axioms LocalPerfectoid.ScottishBook.NilTensor.pi_stable
#print axioms LocalPerfectoid.ScottishBook.problem32_local
#print axioms LocalPerfectoid.ScottishBook.problem32_finite
#print axioms LocalPerfectoid.ScottishBook.problem32_thickened_polydisc
-- Nonreduced finite algebras and split thickenings are included.
#print axioms LocalPerfectoid.ScottishBook.problem3
#print axioms LocalPerfectoid.ScottishBook.problem12_spa
#print axioms LocalPerfectoid.ScottishBook.problem12_cont
#print axioms LocalPerfectoid.ScottishBook.Quot32.tensor_quotient_equiv
#print axioms LocalPerfectoid.ScottishBook.Desc32.gauss_quotient
#print axioms LocalPerfectoid.ScottishBook.Gen32.span_translate
#print axioms LocalPerfectoid.ScottishBook.Taylor32.principal_disc
#print axioms LocalPerfectoid.ScottishBook.Desc32.one_variable
#print axioms LocalPerfectoid.ScottishBook.problem32_hypersurface
#print axioms LocalPerfectoid.ScottishBook.problem32_one_variable
#print axioms LocalPerfectoid.ScottishBook.problem32_hypersurface_presentation
#print axioms LocalPerfectoid.ScottishBook.problem32_one_variable_presentation
#print axioms LocalPerfectoid.ScottishBook.problem32_thickened_hypersurface
#print axioms LocalPerfectoid.ScottishBook.problem32_finite_perfect
#print axioms LocalPerfectoid.ScottishBook.problem32_all_finite
#print axioms LocalPerfectoid.Maximal.problem17_stronglyNoetherian
#print axioms LocalPerfectoid.Maximal.problem17_perfectoid
#print axioms LocalPerfectoid.IntegralChoice.problem8_sheafy
#print axioms LocalPerfectoid.IntegralChoice.problem8_stablyUniform
#print axioms LocalPerfectoid.ScottishBook.problem32_affinoid_hypersurface
#print axioms LocalPerfectoid.ScottishBook.problem32_affinoid_one_variable
#print axioms LocalPerfectoid.ScottishBook.Desc32.affinoid_of_good
#print axioms LocalPerfectoid.ScottishBook.Desc32.ideal_of_primes
#print axioms LocalPerfectoid.ScottishBook.Desc32.tor_induction
#print axioms LocalPerfectoid.ScottishBook.Desc32.closed_induction
#print axioms LocalPerfectoid.NonTate.problem10
#print axioms LocalPerfectoid.NonTate.problem10_pair
#print axioms LocalPerfectoid.IntegralChoice.uniform_iff_intrinsic

#print axioms LocalPerfectoid.ScottishBook.problem32
#print axioms LocalPerfectoid.ScottishBook.problem32_quotient
#print axioms LocalPerfectoid.ScottishBook.problem32_presentation
#print axioms LocalPerfectoid.ScottishBook.problem32_charts
#print axioms LocalPerfectoid.ScottishBook.Ind32.ideals
#print axioms LocalPerfectoid.ScottishBook.Ind32.regular
#print axioms LocalPerfectoid.ScottishBook.IndAlg32.step
#print axioms LocalPerfectoid.ScottishBook.IndWeier32.change_original

/- Direct statement check for Problem 32. The input here is literally any
ideal of a finite-variable Tate algebra. The output is the sheaf condition
on the adic spectrum, expressed with the native presheaf definitions. -/
namespace Problem32Check
open CategoryTheory TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum TopologicalSpace

theorem structureSheaf (K A : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime]
    [IsPerfectoidField p K] [IsPerfectoidTateRing p A]
    (n : ℕ) (J : Ideal (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1))) :
    letI := IsAdicHom.of_isTateRing hA
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
    let C := CompletedTensor K A
      (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1) ⧸ J)
    ∀ Cplus : Subring C, IsRingOfIntegralElements Cplus →
      ∀ P : PairOfDefinition C, P.ringOfDefinition ≤ Cplus →
        Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Cplus))
          (presentationLimitPresheaf P Cplus) := by
  let _ := IsAdicHom.of_isTateRing hA
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
  intro C Cplus hc P hp
  exact isSheaf_presentationLimitPresheaf_of_isSheafyRing P hc hp
    (LocalPerfectoid.ScottishBook.problem32_quotient K A hA p n J)

#print axioms structureSheaf
end Problem32Check

#print axioms LocalPerfectoid.ScottishBook.problem23
#print axioms LocalPerfectoid.ScottishBook.problem23_endomorphism
#print axioms LocalPerfectoid.ScottishBook.problem36
#print axioms LocalPerfectoid.ScottishBook.problem36_criterion
#print axioms LocalPerfectoid.ScottishBook.problem36_abstract
#print axioms ScottishBookTame.Model.completedTame_eq_closure_index
#print axioms LocalPerfectoid.ScottishBook.problem1
#print axioms LocalPerfectoid.ScottishBook.problem1_nondiscrete
#print axioms LocalPerfectoid.ScottishBook.answer1
#print axioms LocalPerfectoid.ScottishBook.problem36_topological
#print axioms LocalPerfectoid.ScottishBook.problem36_abstract_criterion
#print axioms LocalPerfectoid.ScottishBook.problem36_no_parameter_criterion
#print axioms LocalPerfectoid.ScottishBook.problems23_36
#print axioms LocalPerfectoid.ScottishBook.answers23_36

-- Check the exact propositions from the standalone question file.
-- The only project import it needs is the concrete field construction.
open ScottishBookQuestions LocalPerfectoid.ScottishBook in
example : Question1.{0} := answer1
open ScottishBookQuestions LocalPerfectoid.ScottishBook in
example : Question1.{1} := answer1
open ScottishBookQuestions LocalPerfectoid.ScottishBook in
example : ∀ (p : ℕ) [Fact p.Prime],
    (∃! E, IsCompletedTame p E) ∧
    ∀ E, IsCompletedTame p E →
      ¬ Question23 p E ∧ ¬ Necessary36 p E ∧ ContinuousSufficiency36 p E ∧
      ¬ AbstractSufficiency36 p E := answers23_36
#print axioms LocalPerfectoid.ScottishBook.problem1_huber
#print axioms ScottishBookTame.Model.completedTame_eq_closure_separable

-- Problem 9 uses precisely the question about all Huber pairs.
example : ¬ ScottishBookQuestions.Question9.{0} := LocalPerfectoid.ScottishBook.problem9
#print axioms LocalPerfectoid.ScottishBook.problem9
#print axioms LocalPerfectoid.ScottishBook.problem9_complete
#print axioms ScottishBookQuestions.question9_iff_charts

-- Direct comparison with the inclusion of a separated Laurent atlas.
open ScottishEleven in
example :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ IsOpenImmersion C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ IsOpenImmersion (fun n ↦ (C n).baseChange L) := problem11
#print axioms ScottishEleven.problem11
#print axioms ScottishEleven.isOpenImmersion_iff
#print axioms ScottishEleven.scalarExtension
#print axioms ScottishEleven.separated

-- Problem 26. Cohomology of the ordinary analytic structure sheaf.
example : ScottishBookQuestions.Question26 := ScottishBookQuestions.question26
#print axioms ScottishBookQuestions.question26
#print axioms ScottishTwentySix.exists_quasicoherent
#print axioms ScottishTwentySix.Data.not_affinoid
#print axioms ScottishTwentySix.Data.restriction_iso

-- Problem 5. The tensor product with the prescribed scalar actions.
example (p : ℕ) [Fact p.Prime] : ¬ ScottishBookQuestions.Question5 p :=
  LocalPerfectoid.ScottishBook.problem5 p
#print axioms LocalPerfectoid.ScottishBook.problem5
#print axioms ScottishFive.complete_example
#print axioms ScottishFive.int_universallyJapanese
#print axioms ScottishFive.completed_tensor_equiv

-- Problem 37. Excellence and the one-variable Tate algebra.
example : ¬ ScottishBookQuestions.Question37 :=
  LocalPerfectoid.ScottishBook.answer37
#print axioms LocalPerfectoid.ScottishBook.answer37
#print axioms LocalPerfectoid.ScottishBook.problem37
#print axioms ScottishThirtySeven.excellent_field
#print axioms ScottishThirtySeven.strong_of_squared_norm_mul
#print axioms ScottishThirtySeven.not_gring_series

-- Characteristic p in Problem 20 and the topological obstruction in 16.
example (p : ℕ) [Fact p.Prime] : ScottishBookQuestions.Question20CharP p :=
  LocalPerfectoid.ScottishBook.problem20_charP p
#print axioms LocalPerfectoid.ScottishBook.problem20_charP
#print axioms ScottishTwenty.perfectoid_of_integral_swan
#print axioms ScottishTwenty.perfectRing_of_residue_perfect
#print axioms ScottishSixteen.kernel_obstruction
#print axioms ScottishSixteen.no_common_comparison
#print axioms ScottishSixteen.not_quasiSeparated
#print axioms ScottishSixteen.act_involutive
#print axioms ScottishSixteen.act_nontrivial

-- The tower trace criterion in 18 and the derivation obstruction in 30.
open ScottishEighteen TauCeti.Huber TauCeti.Perfectoid in
example {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]
    (p : ℕ) [Fact p.Prime] (L : ℕ → Subring B) (hL : Monotone L)
    (hc : ∀ n, IsClosed (L n : Set B)) (hd : Dense (⋃ n, (L n : Set B)))
    (hpB : IsUnit (p:B) ∨ (p:B) = 0) :
    IsPerfectoidTateRing p B ↔ ∃ n π, Small p (L n) π ∧ LevelTraces p L n π :=
  LocalPerfectoid.ScottishBook.problem18 p L hL hc hd hpB
#print axioms LocalPerfectoid.ScottishBook.problem18
#print axioms ScottishEighteen.level_etale
#print axioms ScottishEighteen.perfectoid_iff_levels
#print axioms ScottishEighteen.trace_frob
#print axioms ScottishThirty.nonnoetherian_stalk_of_derivations

-- The intrinsic tower tests for 18. The collision approximation in 20
-- is checked separately from the analytic inputs on the ideal lattice.
open ScottishEighteen TauCeti.Huber TauCeti.Perfectoid in
example (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
    [∀ i, NormedCommRing (A i)] [∀ i, IsTateRing (A i)] [∀ i, CompleteSpace (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
    {B : Type} [NormedCommRing B] [IsTateRing B] [CompleteSpace B]
    {K : Type} [Field K] (f : K →+* B) (ι : ∀ i, A i →+* B)
    (hι : ∀ i, Isometry (ι i)) (hσ : ∀ i j h x, ι j (σ i j h x) = ι i x)
    (hd : Dense (⋃ i, Set.range (ι i))) :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ :=
  perfectoid_iff_spectral p A σ hA f ι hι hσ hd
#print axioms ScottishEighteen.perfectoid_iff_spectral
#print axioms ScottishEighteen.perfectoid_iff_traceCriterion
#print axioms ScottishTwenty.Collision.root_approximation

-- The tower statement is independent of the particular polynomial construction.
open TauCeti.Perfectoid ScottishBookQuestions in
example (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharP K p] [IsPerfectoidField p K] :
    EtaleTowerCounterexample p K := LocalPerfectoid.ScottishBook.problem21_etale p K

open TauCeti.Perfectoid ScottishBookQuestions in
example (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K p), IsPerfectoidField p K ∧ EtaleTowerCounterexample p K :=
  LocalPerfectoid.ScottishBook.problem21_etale_exists p

open TauCeti.Perfectoid ScottishTwentyFive ScottishTwentyFive.Disc in
example {I K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype I] (F : ↥(Tate I K) →ₐ[K] ↥(Tate I K))
    (hfin : F.Finite) (hflat : F.toRingHom.Flat) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] :
    AffinoidLimit F.toRingHom p ↔
    ∀ a i : I, MvPolynomial.pderiv i
      (((specialFibre F hfin hflat).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0 :=
  problem25_affinoid F hfin hflat p

-- Selected roots of the supplementary proofs for 16, 20, 21, 25, 30 and 39.
#print axioms ScottishSixteen.tests_iff_finiteRows
#print axioms ScottishSixteen.Family.no_least
#print axioms ScottishSixteen.Family.test_sub_iff
#print axioms ScottishSixteen.Family.common_bound_iff
#print axioms ScottishSixteen.Family.countable_refinement
#print axioms ScottishTwenty.Split.perfectoid_split_principal
#print axioms ScottishTwenty.Split.perfectoid_of_split_equations
#print axioms ScottishTwenty.Split.perfectoid_of_principal_pairs
#print axioms ScottishTwenty.Split.perfectoid_of_approximation
#print axioms ScottishTwenty.Split.interpolate
#print axioms ScottishTwenty.Collision.RootLattice.compatible_root
#print axioms ScottishTwenty.completion_of_surjective
#print axioms LocalPerfectoid.ScottishBook.problem21_etale
#print axioms LocalPerfectoid.ScottishBook.problem21_etale_exists
#print axioms ScottishTwentyOne.Gauss.full_pairs
#print axioms ScottishTwentyOne.Gauss.finite_etale_pairs
#print axioms ScottishTwentyOne.Gauss.stronglyNoetherian_D
#print axioms ScottishTwentyOne.Gauss.stablySheafy_D
#print axioms ScottishTwentyFive.Disc.problem25_polydisc
#print axioms ScottishTwentyFive.Disc.problem25_affinoid
#print axioms ScottishTwentyFive.Disc.jacobian_iff
#print axioms ScottishTwentyFive.Disc.perfectoid_of_small_linear
#print axioms ScottishTwentyFive.Isometric.spa_limit
#print axioms ScottishTwentyFive.Presentation.perfectoid_iff
#print axioms ScottishTwentyFive.Isometric.affinoidLimit_iff
#print axioms ScottishThirty.Coordinates.not_noetherian
#print axioms ScottishThirty.Coordinates.not_uniform
#print axioms ScottishThirty.Patching.noetherian_pullback
#print axioms ScottishThirty.Patching.Cut.modulo
#print axioms ScottishThirty.Patching.noetherian_of_singletons
#print axioms ScottishThirty.Patching.noetherian_of_retract
#print axioms ScottishThirty.Patching.rational_subdivision
#print axioms ScottishThirtyNine.level_one_equations
#print axioms ScottishThirtyNine.ratio_ideal
#print axioms ScottishThirtyNine.diagonalPull_cycles
#print axioms ScottishThirtyNine.single_level_iff
#print axioms ScottishThirtyNine.controlled_to_limit
#print axioms ScottishThirtyNine.controlled_of_factor
#print axioms ScottishThirtyNine.finite_refinement_iff
#print axioms ScottishNineteen.laurent_surjective
#print axioms ScottishTwenty.Split.perfectoid_of_aic
#print axioms ScottishTwenty.Split.perfectoid_of_split_pow_surjective
#print axioms ScottishTwenty.Split.perfectoid_split_of_principal_images
#print axioms ScottishBookQuestions.ObstructedPoint.no_atlas
#print axioms ScottishTwentyOne.Gauss.no_perfectoid_atlas

-- APF in the upper numbering. Generic noncoherence and a concrete example at each prime.
open TauCeti.Perfectoid ScottishFourteen in
example (p : ℕ) [Fact p.Prime] :
    ¬ ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
      [NormedAlgebra ℚ_[p] L] (ι : L →ₐ[ℚ_[p]] PadicAlgCl p),
      Isometry ι → Algebra.IsAlgebraic ℚ_[p] L → ¬ Module.Finite ℚ_[p] L →
      IsPerfectoidField p (UniformSpace.Completion L) →
      IsArithmeticallyProfinite ℚ_[p] ι.fieldRange := converse_false p

example (p : ℕ) [Fact p.Prime] :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O),
      CharP O p ∧ PerfectRing O p ∧ ¬IsField O ∧ ¬TauCeti.IsCoherentRing (WittVector p O) :=
  ScottishFifteen.problem15_exists p

#print axioms ScottishFourteen.converse_false
#print axioms ScottishFourteen.problem14
#print axioms ScottishFourteen.finite_unramified_part
#print axioms ScottishFourteen.completion_perfectoid
#print axioms ScottishFifteen.problem15_exists
#print axioms ScottishFifteen.problem15_rank_one
#print axioms ScottishFifteen.missing_cut
#print axioms ScottishFifteen.product_iff
#print axioms ScottishFifteen.exists_dvd_colon
#print axioms ScottishFifteen.dense_values
#print axioms ScottishFifteen.countable_values

-- Open questions 16, 20, 25 and 30.
#print axioms ScottishSixteen.Support.compact_preimage_iff
#print axioms ScottishSixteen.Support.supports_eq
#print axioms ScottishSixteen.Support.classify
#print axioms ScottishSixteen.Support.proj_continuous
#print axioms ScottishSixteen.Support.proj_bijective
#print axioms ScottishSixteen.Support.split_locallyCompact
#print axioms ScottishSixteen.Support.supports_proj
#print axioms ScottishSixteen.Support.split_cover
#print axioms ScottishSixteen.Support.lift_iff
#print axioms ScottishSixteen.Support.realized_iff
#print axioms ScottishSixteen.Support.away_sub_iff
#print axioms ScottishSixteen.Support.realized_iff_top
#print axioms ScottishSixteen.Support.least_iff_orth_top
#print axioms ScottishSixteen.Support.omitted_ideal
#print axioms ScottishSixteen.Support.omitted_tall
#print axioms ScottishSixteen.Support.strict_separation
#print axioms ScottishSixteen.Descent.toK_injective
#print axioms ScottishSixteen.Descent.toK_continuous
#print axioms ScottishSixteen.Descent.eq_base
#print axioms ScottishSixteen.Descent.proper
#print axioms ScottishSixteen.Descent.compact_descent
#print axioms ScottishSixteen.Descent.locally_profinite
#print axioms ScottishSixteen.Support.diagonal
#print axioms ScottishSixteen.Support.countable_criteria
#print axioms ScottishSixteen.Descent.boundary_iff
#print axioms ScottishTwenty.Descent.fixed_precision
#print axioms ScottishTwenty.Descent.fixed_uniform_precision
#print axioms ScottishTwenty.Descent.HasPresentation.root
#print axioms ScottishTwenty.Descent.perfectoid_of_presentations
#print axioms ScottishTwenty.Descent.finite_descent
#print axioms ScottishTwenty.Descent.integral_descent
#print axioms ScottishTwenty.Descent.coefficient_identity
#print axioms ScottishTwenty.Descent.recover_coefficient
#print axioms ScottishTwenty.Descent.scalar_of_coefficients
#print axioms ScottishTwenty.Descent.descend_collision
#print axioms ScottishTwenty.Descent.equivariant_coefficients
#print axioms ScottishTwenty.Descent.descend_equivariant
#print axioms ScottishTwenty.Descent.presentation_of_cover
#print axioms ScottishTwentyFive.field_bound
#print axioms ScottishTwentyFive.normal_bound
#print axioms ScottishTwentyFive.normal_criterion
#print axioms ScottishTwentyFive.Presentation.normal_test
#print axioms ScottishTwentyFive.exists_height
#print axioms ScottishTwentyFive.clear_delay
#print axioms ScottishTwentyFive.rational_bound
#print axioms ScottishTwentyFive.generic_test
#print axioms ScottishTwentyFive.Isometric.generic_affinoid
#print axioms ScottishTwentyFive.GaussPath.rational_of_perfect_residue
#print axioms ScottishTwentyFive.GaussPath.field_iff_limit
#print axioms ScottishTwentyFive.GaussPath.singular
#print axioms ScottishTwentyFive.GaussPath.affinoid_iff
#print axioms ScottishTwentyFive.Disc.gauss_iff
#print axioms ScottishTwentyFive.Disc.problem25_point
#print axioms ScottishTwentyFive.Disc.problem25_residue
#print axioms ScottishThirty.Patching.Endpoint.dense_liftable
#print axioms ScottishThirty.Patching.noetherian_modulo_cut
#print axioms ScottishThirty.Patching.endpoint_of_decay
#print axioms ScottishThirty.Patching.bounded_difference
#print axioms ScottishThirty.Patching.Cut.dense_right
#print axioms ScottishThirty.Patching.Cut.chart_bound
#print axioms ScottishThirty.Patching.onto_of_approx
#print axioms ScottishThirty.Patching.onto_of_terms
#print axioms ScottishThirty.Patching.difference_of_scalar_terms

-- The Gauss field is explicitly constructed. No prescribed field or density
-- hypothesis appears in either of these tests for the polydisc.
open ScottishTwentyFive ScottishTwentyFive.Disc TauCeti.Perfectoid in
example {I K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype I] (f : ↥(Tate I K) →ₐ[K] ↥(Tate I K))
    (hf : f.Finite) (h : f.toRingHom.Flat) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] :
    PerfectRing (normResidue (pointField f hf h)) p ↔ AffinoidLimit f.toRingHom p :=
  ((problem25_residue f hf h p).trans (problem25_polydisc f hf h p)).trans
    (problem25_affinoid f hf h p).symm

-- Return maps on reducible special fibres.
#print axioms ScottishTwentyFive.Components.uniform_height
#print axioms ScottishTwentyFive.Components.criterion
#print axioms ScottishTwentyFive.Components.perfectoid_iff
#print axioms ScottishTwentyFive.Components.residue_towers
#print axioms ScottishTwentyFive.conductor_obstruction
