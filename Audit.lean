import Lean
import LocalPerfectoid

-- The aggregate imports every main-project question Solution and its Challenge.
-- The origin audit includes the new ScottishBook.QuestionNN comparisons.
-- Q07 keeps its separate toolchain and independent audit.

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

-- Extension results on the research branch, including the actual analytic
-- sheaves and the ordered series criterion with its explicit assumptions.
#print axioms ScottishNine.problem9_descent
#print axioms ScottishNine.problem9_split_ascent
#print axioms ScottishNine.problem9_splitting_cover
#print axioms ScottishEleven.problem11_paste
#print axioms ScottishEleven.problem11_analytic
#print axioms ScottishEleven.Analytic.injective_fromCoordinates
#print axioms ScottishEleven.Analytic.finite_representatives
#print axioms ScottishEleven.Refine.diagonal
#print axioms ScottishEleven.Refine.columns
#print axioms ScottishEleven.Refine.chart_covers
#print axioms ScottishEleven.Refine.chart_solve
#print axioms ScottishEleven.Refine.neumann
#print axioms ScottishEleven.Refine.contract
#print axioms ScottishEleven.Refine.aug_cover
#print axioms ScottishEleven.Refine.truncate
#print axioms ScottishEleven.Refine.aug_solve
#print axioms ScottishEleven.Refine.charts
#print axioms ScottishEleven.Refine.surjective_chart
#print axioms ScottishEleven.Refine.local_surjective
#print axioms ScottishEleven.Refine.clopen
#print axioms ScottishEleven.Refine.fraction
#print axioms ScottishEleven.Refine.component
#print axioms ScottishEleven.Refine.gerritzen_grauert
#print axioms ScottishEleven.Refine.standard_domains
#print axioms ScottishEleven.Refine.standard_glue
#print axioms ScottishEleven.Refine.relative_glue
#print axioms ScottishEleven.Refine.simultaneous
#print axioms ScottishEleven.Refine.ratios
#print axioms ScottishEleven.Refine.reduce_maxima
#print axioms ScottishEleven.Refine.reduce_affinoids
#print axioms ScottishEleven.Analytic.finite_intersections
#print axioms ScottishEleven.Analytic.tate_gluing
#print axioms ScottishEleven.Analytic.sheafFor_finite
#print axioms ScottishEleven.Analytic.coordinates_isSheaf
#print axioms ScottishEleven.Analytic.isIso_fromCoordinates
#print axioms ScottishEleven.Analytic.bijective_fromCoordinates
#print axioms ScottishEleven.Analytic.sectionExtension_isBaseChange
#print axioms ScottishEleven.Rigid.Atlas.coequalizer
#print axioms ScottishEleven.Rigid.open_iff_analytic
#print axioms ScottishEleven.Rigid.separated_pasted
#print axioms ScottishEleven.Rigid.scalarExtension_inclusion
#print axioms ScottishEleven.Rigid.AffineBase.universal
#print axioms ScottishEleven.Rigid.AffineBase.naturality
#print axioms ScottishEleven.Rigid.affinoid_extension
#print axioms ScottishEleven.problem11_rigid
#print axioms ScottishSixteen.Support.Sheets.categorical_iff
#print axioms ScottishSixteen.Support.separation
#print axioms ScottishSixteen.ProfiniteChart.perfectoid
#print axioms ScottishSixteen.ProfiniteChart.stable
#print axioms ScottishSixteen.ProfiniteChart.homeomorph
#print axioms ScottishSixteen.ProfiniteChart.map_points
#print axioms ScottishSixteen.ProfiniteChart.existsUnique_map
#print axioms ScottishSixteen.ProfiniteChart.section_of_surjective
#print axioms ScottishSixteen.ProfiniteChart.localEqualizer_affinoid
#print axioms ScottishSixteen.OpenGlue.pb
#print axioms ScottishSixteen.OpenGlue.po
#print axioms ScottishSixteen.OpenGlue.sheets_result
#print axioms ScottishSixteen.Twisted.invariant_desc
#print axioms ScottishSixteen.Twisted.result
#print axioms ScottishSixteen.ProfiniteChart.test_ext
#print axioms ScottishSixteen.Twisted.quotient_adic
#print axioms ScottishSixteen.Twisted.adic_result
#print axioms ScottishSixteen.Support.Perf.v_kernel
#print axioms ScottishSixteen.Support.Perf.cover_iff
#print axioms ScottishSixteen.Support.Perf.open_pushout
#print axioms ScottishSixteen.Support.Perf.v_quotient
#print axioms ScottishSixteen.Support.Perf.categorical_criterion
#print axioms ScottishSixteen.Support.Perf.Represented.cover
#print axioms ScottishSixteen.Support.Perf.Atlas.geometric
#print axioms ScottishSixteen.Support.Perf.no_presentation
#print axioms ScottishSixteen.Support.Perf.strict_separation_action
#print axioms ScottishSixteen.Support.Perf.pro_probe
#print axioms ScottishSixteen.Support.Perf.model_pro
#print axioms ScottishSixteen.Support.Perf.quotient_criteria
#print axioms ScottishSixteen.Support.Perf.pro_criteria
#print axioms ScottishSixteen.Support.Perf.pro_affinoid
#print axioms ScottishSixteen.Support.Perf.action_pro
#print axioms ScottishSixteen.Support.Perf.diamond_criteria
#print axioms ScottishSixteen.Support.Perf.Diamond.effective
#print axioms ScottishSixteen.Support.Perf.no_diamond_quotient
#print axioms ScottishSixteen.Support.Perf.separate_diamond_quotient
#print axioms ScottishSixteen.Support.Perf.hasCoequalizer_iff
#print axioms ScottishSixteen.Support.Perf.involution_no_coequalizer
#print axioms ScottishSixteen.Support.Perf.pro_quotient
#print axioms ScottishSixteen.Support.Perf.Etale.source_diamond
#print axioms ScottishSixteen.Support.Perf.Etale.diamond_iff
#print axioms ScottishSixteen.Support.Perf.Etale.simultaneous
#print axioms ScottishSixteen.Support.Perf.Etale.involution_no_coequalizer
#print axioms ScottishSixteen.Support.Perf.Etale.interpolate
#print axioms ScottishSixteen.Support.Perf.Etale.extend_pair
#print axioms ScottishSixteen.Support.Perf.Etale.saturated
#print axioms ScottishSixteen.Support.Perf.Etale.Kernel.pullback
#print axioms ScottishSixteen.Support.Perf.Etale.hasCoequalizer_iff
#print axioms ScottishSixteen.Support.Perf.Etale.both_sites
#print axioms ScottishSixteen.Support.Perf.Etale.separation
#print axioms ScottishSixteen.Support.Perf.Etale.orbit_iff
#print axioms ScottishSixteen.Support.Perf.orbit_iff
#print axioms ScottishSixteen.Support.Perf.Etale.colimit_iff
#print axioms ScottishSixteen.Support.Perf.colimit_iff
#print axioms ScottishSixteen.Support.Orbit.Least.minimal_iff
#print axioms ScottishSixteen.Support.Orbit.Least.quotient_iff_least
#print axioms ScottishSixteen.Support.Perf.Etale.least_fixed
#print axioms ScottishSixteen.Support.Perf.least_fixed
#print axioms ScottishSixteen.Support.Perf.Etale.quotient_tests
#print axioms ScottishSixteen.Support.Perf.quotient_tests
#print axioms ScottishSixteen.Support.Perf.Space.basisEquiv
#print axioms ScottishSixteen.Support.Perf.Space.v_cover_iff
#print axioms ScottishSixteen.Support.Perf.Space.pro_generated
#print axioms ScottishSixteen.Support.Perf.Space.extend
#print axioms ScottishSixteen.Support.Perf.Space.pair_iff
#print axioms ScottishSixteen.Support.Perf.Space.pro_iff
#print axioms ScottishSixteen.Support.Perf.Space.v_iff
#print axioms ScottishSixteen.Support.Perf.Space.presentation_iff
#print axioms ScottishSixteen.Support.Perf.Space.pro_quotient_tests
#print axioms ScottishSixteen.Support.Perf.Space.v_quotient_tests
#print axioms ScottishEighteen.Tower.affinoid_perfectoid_iff
#print axioms ScottishEighteen.Analytic.embedding
#print axioms ScottishEighteen.Analytic.closed
#print axioms ScottishEighteen.Analytic.perfectoid_iff
#print axioms ScottishEighteen.Analytic.comparison
#print axioms ScottishEighteen.Frames.reduce_surjective
#print axioms ScottishEighteen.Frames.project_surjective
#print axioms ScottishEighteen.Frames.locally_constant
#print axioms ScottishEighteen.Frames.faithfully_finite
#print axioms ScottishEighteen.Frames.frameIso_natural
#print axioms ScottishEighteen.Frames.finite_etale
#print axioms ScottishEighteen.Frames.map_comp
#print axioms ScottishEighteen.Frames.pairMap_etale
#print axioms ScottishEighteen.Frames.embedding
#print axioms ScottishEighteen.Frames.faithful_base
#print axioms ScottishEighteen.Frames.sheafy
#print axioms ScottishEighteen.Frames.adic_etale
#print axioms ScottishEighteen.Frames.adic_surjective
#print axioms ScottishEighteen.Frames.adic_etale_base
#print axioms ScottishEighteen.Frames.adic_surjective_base
#print axioms ScottishEighteen.Frames.perfectoid_iff
#print axioms ScottishEighteen.Analytic.plus_integral
#print axioms ScottishEighteen.Analytic.limitPair_plus
#print axioms ScottishEighteen.Analytic.plus_comparison
#print axioms ScottishEighteen.Frames.projection_comp
#print axioms ScottishEighteen.Frames.comparison
#print axioms ScottishEighteen.Affinoid.equivalence
#print axioms ScottishEighteen.Affinoid.etale_cover
#print axioms ScottishEighteen.Affinoid.includes
#print axioms ScottishEighteen.Affinoid.monodromy
#print axioms ScottishEighteen.Affinoid.classification
#print axioms ScottishEighteen.Affinoid.classification_action
#print axioms ScottishEighteen.Affinoid.frame
#print axioms ScottishEighteen.Affinoid.frame_natural
#print axioms ScottishEighteen.Affinoid.finite_transition
#print axioms ScottishEighteen.Affinoid.onto_transition
#print axioms ScottishEighteen.Affinoid.onto_base
#print axioms ScottishEighteen.Affinoid.perfectoid_iff
#print axioms ScottishEighteen.Patch.surjective_left
#print axioms ScottishEighteen.Patch.universal
#print axioms ScottishEighteen.Patch.detect
#print axioms ScottishEighteen.Patch.descend
#print axioms ScottishEighteen.Patch.laurent
#print axioms ScottishEighteen.Patch.Represents.pushout
#print axioms ScottishEighteen.Patch.pair_change
#print axioms ScottishEighteen.Patch.glue
#print axioms ScottishEighteen.Patch.recover
#print axioms ScottishEighteen.Patch.pair_glue
#print axioms ScottishEighteen.Patch.Square.glue
#print axioms ScottishEighteen.Patch.laurent_square
#print axioms ScottishEighteen.Patch.Chart.presentation
#print axioms ScottishEighteen.Affinoid.covers_iff
#print axioms ScottishEighteen.Frames.reconstruct
#print axioms ScottishEighteen.Affinoid.adic_cover_iff
#print axioms ScottishEighteen.Affinoid.frame_tower
#print axioms ScottishEighteen.Affinoid.ambient_square
#print axioms ScottishEighteen.Affinoid.continuous_inclusion
#print axioms ScottishEighteen.Affinoid.clopen_finite
#print axioms ScottishEighteen.Affinoid.epi_restrict
#print axioms ScottishEighteen.Affinoid.etale_frame_tower
#print axioms ScottishEighteen.Patch.Chart.dominance
#print axioms ScottishEighteen.Effective.effective
#print axioms ScottishEighteen.Affinoid.effective_on_open
#print axioms ScottishEighteen.Patch.Chart.discrete
#print axioms ScottishEighteen.Affinoid.Site.ordinary
#print axioms ScottishEighteen.Affinoid.Site.local_model
#print axioms ScottishEighteen.Affinoid.Site.local_above
#print axioms ScottishEighteen.Affinoid.Site.finite_representation
#print axioms ScottishEighteen.Affinoid.Site.represented
#print axioms ScottishEighteen.Affinoid.Site.split
#print axioms ScottishEighteen.Affinoid.local_frame_tower
#print axioms ScottishEighteen.Affinoid.Site.frames_sheaf
#print axioms ScottishEighteen.Affinoid.Site.full_of_finite
#print axioms ScottishEighteen.Affinoid.Site.frame_works
#print axioms ScottishEighteen.Affinoid.full_frame_tower
#print axioms ScottishEighteen.Affinoid.Site.frame_iff
#print axioms ScottishEighteen.Affinoid.Site.hasLocalLifts
#print axioms ScottishEighteen.perfectoid_iff_traces_any
#print axioms ScottishEighteen.perfectoid_iff_traceCriterion_any
#print axioms ScottishEighteen.perfectoid_iff_spectral_any
#print axioms ScottishEighteen.Affinoid.Successive.comparison
#print axioms ScottishEighteen.Affinoid.arbitrary_frame_tower
#print axioms ScottishEighteen.Affinoid.finite_epi_iff
#print axioms ScottishEighteen.Affinoid.lifts_iff_epi
#print axioms ScottishEighteen.Affinoid.reductions_iff
#print axioms ScottishEighteen.Affinoid.reduction_frame_tower
#print axioms ScottishEighteen.Affinoid.Site.epi_iff_quotient
#print axioms ScottishEighteen.Affinoid.Site.reductions_iff_quotients
#print axioms ScottishEighteen.Affinoid.Site.quotient_frame_tower
#print axioms ScottishEighteen.Affinoid.Site.rank_sheaf
#print axioms ScottishEighteen.Affinoid.variable_frame_tower
#print axioms ScottishEighteen.Affinoid.Site.Quot.cokernel_surjective
#print axioms ScottishEighteen.Affinoid.variable_reduction_of_quotient
#print axioms ScottishEighteen.Affinoid.cofinal_quotient_frame_tower
#print axioms ScottishTwenty.Collision.AlgebraicApproximation.fixed
#print axioms ScottishTwenty.Kummer.data_of_integral
#print axioms ScottishTwenty.Kummer.data_of_perfectoid
#print axioms ScottishTwenty.Kummer.Data.surjective
#print axioms ScottishTwenty.Kummer.Data.next
#print axioms ScottishTwenty.Kummer.Data.integral
#print axioms ScottishTwenty.Kummer.Data.trace_weight
#print axioms ScottishTwenty.Kummer.Data.adjoin_trace_one
#print axioms ScottishTwenty.Kummer.trace_integral
#print axioms ScottishTwenty.Kummer.Data.adjoin_retract
#print axioms ScottishTwenty.Fourier.Balanced.factor_improved
#print axioms ScottishTwenty.Fourier.seed
#print axioms ScottishTwenty.Fourier.chain
#print axioms ScottishTwenty.Fourier.Chain.product
#print axioms ScottishTwenty.Fourier.approximation
#print axioms ScottishTwenty.Fourier.approximation_exists
#print axioms ScottishTwenty.Fourier.Approximation.decay
#print axioms ScottishTwenty.Fourier.Approximation.cauchy_norm
#print axioms ScottishTwenty.Collision.clear_loss
#print axioms ScottishTwenty.Collision.radical_limit
#print axioms ScottishTwenty.Kummer.Data.integral_image
#print axioms ScottishTwenty.Kummer.Data.integral_limit
#print axioms ScottishTwenty.Fourier.roots_exists
#print axioms ScottishTwenty.Fourier.fold_identity
#print axioms ScottishTwenty.Fourier.Roots.folded_power
#print axioms ScottishTwenty.Fourier.radical_of_arrays
#print axioms ScottishTwenty.Fourier.constants
#print axioms ScottishTwenty.Fourier.coefficient_bound
#print axioms ScottishTwenty.Fourier.Approximation.projected
#print axioms ScottishTwenty.Fourier.near_branch
#print axioms ScottishTwenty.Fourier.stage
#print axioms ScottishTwenty.Fourier.of_trace_formula
#print axioms ScottishTwenty.Kummer.Node.Split.expandMonomial
#print axioms ScottishTwenty.Kummer.Node.Split.expandScalar
#print axioms ScottishTwenty.Fourier.trace_formula
#print axioms ScottishTwenty.Fourier.uniform_approximation
#print axioms ScottishTwenty.Fourier.algebraic_approximation
#print axioms ScottishTwenty.perfectoid_approximation
#print axioms ScottishTwenty.perfectoid_lattice
#print axioms ScottishTwenty.perfectoid_collisions
#print axioms ScottishTwenty.perfectoid_radical_quotient
#print axioms ScottishTwenty.Split.perfectoid_subalgebra
#print axioms ScottishTwenty.Split.perfectoid_split
#print axioms ScottishTwenty.Descent.collision_square
#print axioms ScottishTwenty.Descent.rotate_apply
#print axioms ScottishTwenty.Descent.presentation_of_family
#print axioms ScottishTwenty.Descent.evaluation
#print axioms ScottishTwenty.Descent.perfect_residue
#print axioms ScottishTwenty.Descent.integral_perfect_residue
#print axioms ScottishTwenty.Descent.presentation_of_evaluation
#print axioms ScottishTwenty.Descent.presentation_of_splitting
#print axioms ScottishTwenty.Descent.lift_integral
#print axioms ScottishTwenty.Descent.lift_family
#print axioms ScottishTwenty.Descent.perfectoid_of_scaled
#print axioms ScottishTwenty.Descent.scaled_of_evaluation
#print axioms ScottishTwenty.Descent.scaled_of_splitting
#print axioms ScottishTwenty.Descent.perfectoid_of_splitting
#print axioms ScottishTwenty.Descent.perfectoid_monogenic
#print axioms ScottishTwenty.Descent.perfectoid_subextension
#print axioms ScottishTwenty.Kummer.divider_linear
#print axioms ScottishTwenty.Kummer.divider_trace
#print axioms ScottishTwenty.Kummer.Data.scaled_mem
#print axioms ScottishTwenty.Kummer.Data.unscale
#print axioms ScottishTwenty.Kummer.frobenius_plus
#print axioms ScottishTwenty.Kummer.perfectoid_powerBasis
#print axioms ScottishTwenty.Kummer.perfectoid_full
#print axioms ScottishTwenty.Fourier.Deep.approximation
#print axioms ScottishTwenty.Fourier.trace_formula_at
#print axioms ScottishTwenty.Fourier.Deep.power_limit
#print axioms ScottishTwenty.Fourier.Deep.sharp
#print axioms ScottishTwenty.SwanSeminormal.divide
#print axioms ScottishTwenty.Tame.fraction
#print axioms ScottishTwenty.Tame.precision
#print axioms ScottishTwenty.Tame.sum_surjective
#print axioms ScottishTwenty.Tame.perfectoid_sum
#print axioms ScottishTwenty.Tame.perfectoid_cyclic
#print axioms ScottishTwenty.Tame.perfectoid_involution
#print axioms ScottishTwenty.Tame.perfectoid_quadratic
#print axioms ScottishTwenty.Wild.divide_difference
#print axioms ScottishTwenty.Wild.root_discriminant
#print axioms ScottishTwenty.Wild.error_pow
#print axioms ScottishTwenty.Wild.quadratic
#print axioms ScottishTwenty.Wild.frobenius_two
#print axioms ScottishTwenty.Wild.perfectoid_quadratic
#print axioms ScottishTwenty.Wild.perfectoid_involution
#print axioms ScottishTwenty.Orbit.surjective
#print axioms ScottishTwenty.Tail.uniform
#print axioms ScottishTwenty.Tail.unscale
#print axioms ScottishTwenty.Branch.branch
#print axioms ScottishTwenty.Tail.correction
#print axioms ScottishTwenty.Tail.perfect
#print axioms ScottishTwenty.Wild.perfectoid_cyclic
#print axioms ScottishTwenty.SwanAscent.swan
#print axioms ScottishTwenty.Cyclo.swan
#print axioms ScottishTwenty.lattice_perfectoid
#print axioms ScottishTwenty.Cyclo.integral
#print axioms ScottishTwenty.Cyclo.parameter_exists
#print axioms ScottishTwenty.Cyclo.descend
#print axioms ScottishTwenty.Cyclo.frobenius
#print axioms ScottishTwenty.Cyclo.perfectoid
#print axioms ScottishTwenty.Laurent.exists_cut
#print axioms ScottishTwenty.Laurent.approximate_ratio
#print axioms ScottishTwenty.Laurent.perfectoid_swan
#print axioms ScottishTwenty.Envelope.swan
#print axioms ScottishTwenty.Envelope.fixed
#print axioms ScottishTwenty.Envelope.ambient
#print axioms ScottishTwenty.Envelope.cyclic
#print axioms ScottishTwenty.Envelope.prime
#print axioms ScottishTwenty.Envelope.closed
#print axioms ScottishTwenty.Envelope.complete_action
#print axioms ScottishTwenty.Envelope.cover
#print axioms ScottishTwenty.Envelope.perfectoid
#print axioms ScottishTwenty.Envelope.monogenic
#print axioms ScottishTwenty.Envelope.reflect_frobenius
#print axioms ScottishTwenty.completion_iff_roots
#print axioms ScottishTwenty.completion_iff_mod_p
#print axioms ScottishTwenty.Kummer.cyclic
#print axioms ScottishTwenty.Envelope.radical_monogenic
#print axioms ScottishTwenty.Cyclo.tate
#print axioms ScottishTwenty.Cyclo.plus_eq
#print axioms ScottishTwenty.Cyclo.via_radical
#print axioms ScottishTwenty.perfectoid_radical
#print axioms ScottishTwenty.Subintegral.lift
#print axioms ScottishTwenty.SwanObject.universal
#print axioms ScottishTwenty.SwanMap.cyclic
#print axioms ScottishTwenty.Cyclo.base_swanMap
#print axioms ScottishTwenty.perfectoid_subintegral_radical
#print axioms ScottishTwenty.SwanObject.perfectoid_radical
#print axioms ScottishTwenty.Image.dense
#print axioms ScottishTwenty.Image.dense_subintegral
#print axioms ScottishTwenty.perfectoid_of_subintegral_image
#print axioms ScottishTwenty.perfectoid_radical_fibres
#print axioms ScottishTwenty.Tame.root_perfectoid
#print axioms ScottishTwenty.Tame.orbit_pow
#print axioms ScottishTwenty.Tame.characters
#print axioms ScottishTwenty.Tame.sum_lattice
#print axioms ScottishTwenty.Tame.orbit_radical
#print axioms ScottishTwenty.Tame.trace_error
#print axioms ScottishTwenty.Tame.cyclic_surjective
#print axioms ScottishTwenty.Tame.perfectoid_tame
#print axioms ScottishTwenty.Tame.perfectoid_prime
#print axioms ScottishTwenty.Descent.geometric
#print axioms ScottishTwenty.Tame.moment_eq
#print axioms ScottishTwenty.Tame.lifts
#print axioms ScottishTwenty.Tame.descend_moment
#print axioms ScottishTwenty.Tame.radical_sum
#print axioms ScottishTwenty.perfectoid_subintegral_tame
#print axioms ScottishTwenty.SwanObject.perfectoid_tame
#print axioms ScottishTwenty.perfectoid_tame_fibres
#print axioms ScottishTwenty.perfectoid_prime_fibres
#print axioms ScottishTwenty.Solvable.enlarge
#print axioms ScottishTwenty.Solvable.tower
#print axioms ScottishTwenty.Solvable.cover
#print axioms ScottishTwenty.Solvable.extension
#print axioms ScottishTwenty.Solvable.perfectoid
#print axioms ScottishTwenty.Solvable.target
#print axioms ScottishTwenty.Solvable.of_splitting
#print axioms ScottishTwenty.Ordered.lift_action
#print axioms ScottishTwenty.Ordered.symmetric
#print axioms ScottishTwenty.Ordered.complete_action
#print axioms ScottishTwenty.Ordered.cover
#print axioms ScottishTwenty.Ordered.reduction_of_equations
#print axioms ScottishTwenty.Ordered.reduction
#print axioms ScottishTwenty.Ordered.symmetric_iff
#print axioms ScottishTwenty.Ordered.finite_group_iff
#print axioms ScottishTwenty.Ordered.swan_quotient
#print axioms ScottishTwenty.Ordered.split_quartic
#print axioms ScottishTwenty.Ordered.quartic
#print axioms ScottishTwenty.Ordered.quartic_seminormalization
#print axioms ScottishTwenty.Image.evaluation_perfectoid
#print axioms ScottishTwenty.Image.source
#print axioms ScottishTwenty.Image.all_bounded
#print axioms ScottishTwenty.Image.hit
#print axioms ScottishTwenty.Image.generated
#print axioms ScottishTwenty.Image.from_equation
#print axioms ScottishTwenty.Image.solvable_generators
#print axioms ScottishTwenty.Image.solvable_subintegral
#print axioms ScottishTwenty.Solvable.Radical.split
#print axioms ScottishTwenty.Solvable.split_of_power
#print axioms ScottishTwenty.perfectoid_subintegral_power
#print axioms ScottishTwenty.SwanObject.perfectoid_power
#print axioms ScottishTwenty.perfectoid_power_fibres
#print axioms ScottishTwenty.perfectoid_family
#print axioms ScottishTwenty.SwanObject.family
#print axioms ScottishTwenty.SwanObject.finite_iff_monic
#print axioms ScottishTwenty.SwanObject.finite_iff_symmetric
#print axioms ScottishTwenty.Tail.completion_iff_swan
#print axioms ScottishTwenty.Tail.symmetric_iff_swan
#print axioms ScottishTwenty.Tail.special_product_iff
#print axioms ScottishTwenty.Tail.specialCase_iff
#print axioms ScottishTwenty.Tail.reduction
#print axioms ScottishTwenty.Separation.scaled
#print axioms ScottishTwenty.Separation.Separated.roots
#print axioms ScottishTwenty.Separation.perfectoid
#print axioms ScottishTwenty.Separation.solvable_kernel
#print axioms ScottishTwenty.Separation.roots_iff
#print axioms ScottishTwenty.Separation.integral_iff
#print axioms ScottishTwenty.Separation.perfectoid_of_differences
#print axioms ScottishTwenty.Separation.perfectoid_iff_differences
#print axioms ScottishTwenty.Separation.Wild.fixed_root
#print axioms ScottishTwenty.Separation.Wild.coset_power
#print axioms ScottishTwenty.Separation.Wild.bound
#print axioms ScottishTwenty.Separation.Wild.roots
#print axioms ScottishTwenty.Separation.wild_integral_iff
#print axioms ScottishTwenty.Separation.perfectoid_iff_fixed_ideals
#print axioms ScottishTwenty.Separation.Wild.fixed_root_at
#print axioms ScottishTwenty.Separation.Wild.bound_at
#print axioms ScottishTwenty.Separation.Wild.roots_at
#print axioms ScottishTwenty.Separation.precision_ideal
#print axioms ScottishTwenty.Separation.fibre_of_perfectoid
#print axioms ScottishTwenty.Separation.perfectoid_iff_fibre
#print axioms ScottishTwenty.Content.principal_at
#print axioms ScottishTwenty.Content.principal
#print axioms ScottishTwenty.Content.critical
#print axioms ScottishTwenty.Content.simple_roots
#print axioms ScottishTwenty.Content.lattice
#print axioms ScottishTwenty.Content.perfectoid
#print axioms ScottishTwenty.Content.power_closure
#print axioms ScottishTwenty.Content.closure_sq
#print axioms ScottishTwenty.Content.radical_closure
#print axioms ScottishTwenty.Content.vertical_at
#print axioms ScottishTwenty.Content.vertical
#print axioms ScottishTwenty.Content.OrderCut.add
#print axioms ScottishTwenty.Content.coefficient_divide
#print axioms ScottishTwenty.Content.advance
#print axioms ScottishTwenty.Content.expansion
#print axioms ScottishTwenty.Content.coefficient_approx
#print axioms ScottishTwenty.Content.Full.etale
#print axioms ScottishTwenty.Content.full_iff_etale
#print axioms ScottishTwenty.Content.perfect_residue
#print axioms ScottishTwenty.Content.full
#print axioms ScottishTwenty.Content.swan_etale
#print axioms ScottishTwenty.Content.lattice_roots
#print axioms ScottishTwenty.Content.lattice_etale
#print axioms ScottishTwenty.Content.perfectoid_projective
#print axioms ScottishTwenty.Content.DividesAt.image
#print axioms ScottishTwenty.Content.approximate
#print axioms ScottishTwenty.Content.bound
#print axioms ScottishTwenty.Content.lose_one
#print axioms ScottishTwenty.Content.order_series
#print axioms ScottishTwenty.Content.tate_deep
#print axioms ScottishTwenty.Content.vertical_tate
#print axioms ScottishTwenty.Content.divide_sum
#print axioms ScottishTwenty.Content.tate_bound
#print axioms ScottishTwenty.Content.full_tate
#print axioms ScottishTwenty.Content.swan_etale_tate
#print axioms ScottishTwenty.Content.product_bijective
#print axioms ScottishTwenty.Content.fibre_roots
#print axioms ScottishTwenty.Content.lift_integral
#print axioms ScottishTwenty.Content.descend_coord
#print axioms ScottishTwenty.Content.descend_root
#print axioms ScottishTwenty.Content.etale_swan
#print axioms ScottishTwenty.Content.plus_integral
#print axioms ScottishTwenty.Content.perfectoid_of_moduleTopology
#print axioms ScottishTwenty.Content.moduleTopology_iff
#print axioms ScottishTwenty.Content.etale_iff
#print axioms ScottishTwenty.Content.integral_from_model
#print axioms ScottishTwenty.Content.perfectoid_of_etale_model
#print axioms ScottishTwenty.Content.swan_regular
#print axioms ScottishTwenty.Content.swan_generic
#print axioms ScottishTwenty.Content.swan_pullback
#print axioms ScottishTwenty.Content.swan_glue
#print axioms ScottishTwenty.Content.integral_perfectoid_swan
#print axioms ScottishTwenty.Content.integral_etale_iff_projective_swan
#print axioms ScottishTwenty.Content.etale_iff_projective_swan
#print axioms ScottishTwenty.Content.perfectoid_of_swan_model
#print axioms ScottishTwenty.Content.projective_swan_iff
#print axioms ScottishTwenty.Separation.fibreTest_iff_prime_powers
#print axioms ScottishTwenty.Separation.fibreTest_of_representatives
#print axioms ScottishTwenty.Separation.groupCase_iff_prime_powers
#print axioms ScottishTwenty.SwanObject.finite_iff_prime_powers
#print axioms ScottishTwenty.SwanObject.finite_iff_cycle_types
#print axioms ScottishTwenty.Separation.Coinduce.product
#print axioms ScottishTwenty.Separation.OperatorCase.of_embedding
#print axioms ScottishTwenty.SwanObject.finite_iff_regular
#print axioms ScottishTwenty.Fourier.Deep.remove_loss
#print axioms ScottishTwenty.Fourier.Deep.unscaled
#print axioms ScottishTwenty.Tame.radical_precision
#print axioms ScottishTwenty.Tame.cyclic_bound
#print axioms ScottishTwenty.Tame.completion_of_bound
#print axioms ScottishTwenty.Tame.perfectoid_tame_any
#print axioms ScottishTwenty.Solvable.tower_any
#print axioms ScottishTwenty.Solvable.perfectoid_order
#print axioms ScottishTwenty.Solvable.target_order
#print axioms ScottishTwenty.Tame.perfectoid_sum_any
#print axioms ScottishTwenty.SwanObject.perfectoid_tame_any
#print axioms ScottishTwenty.perfectoid_tame_fibres_any
#print axioms ScottishTwenty.perfectoid_tame_family
#print axioms ScottishTwenty.SwanObject.tame_family
#print axioms ScottishTwenty.Image.from_quartic
#print axioms ScottishTwenty.perfectoid_small_family
#print axioms ScottishTwenty.SwanObject.four_generators
#print axioms ScottishTwenty.SwanObject.four_generators_of_lt
#print axioms ScottishTwenty.Involution.uniform_collision
#print axioms ScottishTwenty.Involution.contract
#print axioms ScottishTwenty.Involution.fibre_root
#print axioms ScottishTwenty.Involution.uniform_roots
#print axioms ScottishTwenty.Involution.perfectoid_two
#print axioms ScottishTwenty.Quadratic.action
#print axioms ScottishTwenty.Image.from_quadratic
#print axioms ScottishTwenty.perfectoid_quadratic_family
#print axioms ScottishTwenty.SwanObject.two_generators
#print axioms ScottishTwenty.Vertical.uniform_roots
#print axioms ScottishTwenty.Vertical.perfectoid_cyclic
#print axioms ScottishTwenty.Vertical.change_base
#print axioms ScottishTwenty.Vertical.prime_case
#print axioms ScottishTwenty.Vertical.prime_or_one
#print axioms ScottishTwenty.Vertical.perfectoid
#print axioms ScottishTwenty.Solvable.enlarge_perfect_residue
#print axioms ScottishTwenty.Solvable.enlarge_any
#print axioms ScottishTwenty.Solvable.completed_any
#print axioms ScottishTwenty.Solvable.invariant_of_closed_any
#print axioms ScottishTwenty.Solvable.extension_any
#print axioms ScottishTwenty.Solvable.perfectoid_any
#print axioms ScottishTwenty.Solvable.target_any
#print axioms ScottishTwenty.Solvable.of_splitting_any
#print axioms ScottishTwenty.Solvable.split_of_power_any
#print axioms ScottishTwenty.Image.solvable_subintegral_any
#print axioms ScottishTwenty.SwanObject.perfectoid_power_any
#print axioms ScottishTwenty.perfectoid_power_fibres_any
#print axioms ScottishTwenty.perfectoid_family_any
#print axioms ScottishTwenty.SwanObject.family_any
#print axioms ScottishTwenty.Image.from_quartic_any
#print axioms ScottishTwenty.SwanObject.four_generators_any
#print axioms ScottishBook.Question20.split
#print axioms LocalPerfectoid.ScottishBook.problem21_etale_exists
#print axioms ScottishTwentyOne.Gauss.no_model_after_sheafification
#print axioms ScottishTwentyOne.Gauss.fibre_dense
#print axioms ScottishTwentyOne.Gauss.split_fibre
#print axioms ScottishTwentyOne.Gauss.splits
#print axioms ScottishTwentyOne.TameRoot.division_of_split
#print axioms ScottishTwentyOne.TameRoot.graph_dvd
#print axioms ScottishTwentyOne.TameRoot.small_lift
#print axioms ScottishTwentyOne.TameRoot.dense_divisor
#print axioms ScottishTwentyOne.TameRoot.complete_inducing
#print axioms ScottishTwentyOne.TameRoot.loc_inducing
#print axioms ScottishTwentyOne.TameRoot.propagates
#print axioms ScottishTwentyOne.TameRoot.uniform_tensor
#print axioms ScottishTwentyOne.TameRoot.branch_steps
#print axioms ScottishTwentyOne.TameRoot.etale_tensor
#print axioms ScottishTwentyOne.TameRoot.etale_steps
#print axioms ScottishTwentyOne.TameRoot.strict_laurent
#print axioms ScottishTwentyOne.TameRoot.stable_basis
#print axioms ScottishTwentyOne.TameRoot.stable
#print axioms ScottishTwentyOne.Gauss.stable_limit
#print axioms ScottishTwentyOne.Gauss.sheafy_limit
#print axioms ScottishTwentyOne.no_chart
#print axioms ScottishTwentyOne.no_space
#print axioms ScottishTwentyOne.Tilde.comparison
#print axioms ScottishTwentyOne.Gauss.limit_comparison
#print axioms ScottishTwentyOne.Gauss.limit_surjective
#print axioms ScottishTwentyOne.Gauss.dense_limit
#print axioms ScottishTwentyOne.Gauss.dense_pullbacks_limit
#print axioms ScottishTwentyOne.Gauss.projection_comp
#print axioms ScottishTwentyOne.Gauss.transition_etale
#print axioms ScottishTwentyOne.Gauss.tilde_limit
#print axioms ScottishBook.Question21.not_perfectoid_space
#print axioms ScottishBook.Question21.sheafy_tower
#print axioms ScottishBook.Question21.tower
#print axioms ScottishBook.Question25.solution
#print axioms ScottishTwentyFive.Components.perfectoid_iff_permuted
#print axioms ScottishTwentyFive.Generic.faithful
#print axioms ScottishTwentyFive.Generic.fractions
#print axioms ScottishTwentyFive.Generic.finite_normalization
#print axioms ScottishTwentyFive.Generic.permutation
#print axioms ScottishTwentyFive.Generic.action
#print axioms ScottishTwentyFive.Generic.degree
#print axioms ScottishTwentyFive.Generic.rank_eq
#print axioms ScottishTwentyFive.Generic.criterion
#print axioms ScottishTwentyFive.Affinoid.generate
#print axioms ScottishTwentyFive.Affinoid.data
#print axioms ScottishTwentyFive.Affinoid.reduction_criterion
#print axioms ScottishTwentyFive.Affinoid.presentation
#print axioms ScottishTwentyFive.Affinoid.comparison
#print axioms ScottishTwentyFive.Affinoid.perfectoid_iff
#print axioms ScottishTwentyFive.Affinoid.of_presentation
#print axioms ScottishTwentyFive.Affinoid.necessary
#print axioms ScottishTwentyFive.Affinoid.paths
#print axioms ScottishTwentyFive.Affinoid.of_paths
#print axioms ScottishTwentyFive.Affinoid.realizes
#print axioms ScottishTwentyFive.Affinoid.affinoid_iff_precision
#print axioms ScottishTwentyFive.Affinoid.affinoid_iff_limit
#print axioms ScottishTwentyFive.Affinoid.necessary_affinoid
#print axioms ScottishTwentyFive.Affinoid.affinoid_iff
#print axioms ScottishTwentyFive.Eventual.paths
#print axioms ScottishTwentyFive.Eventual.image_iff
#print axioms ScottishTwentyFive.Eventual.affinoid_iff_precision
#print axioms ScottishTwentyFive.Eventual.necessary
#print axioms ScottishTwentyFive.Eventual.simultaneous
#print axioms ScottishTwentyFive.Eventual.affinoid_iff
#print axioms ScottishTwentyFive.Eventual.integral_ascent
#print axioms ScottishTwentyFive.Eventual.condition_ascent
#print axioms ScottishTwentyFive.Eventual.Scalar.descends
#print axioms ScottishTwentyFive.Eventual.Scalar.criterion
#print axioms ScottishTwentyFive.Eventual.criterion_galois
#print axioms ScottishTwentyFive.Eventual.almost_orthogonal
#print axioms ScottishTwentyFive.Eventual.perfectoid_extension
#print axioms ScottishTwentyFive.Eventual.bounded_test
#print axioms ScottishTwentyFive.Eventual.scalar_ascent
#print axioms ScottishTwentyFive.Eventual.Scalar.finite_extension_iff
#print axioms ScottishTwentyFive.Eventual.Scalar.arbitrary_extension_iff
#print axioms ScottishTwentyFive.Eventual.distinguished
#print axioms ScottishTwentyFive.Eventual.radical_test
#print axioms ScottishTwentyFive.Eventual.leading_of_regular
#print axioms ScottishTwentyFive.Eventual.regular_test
#print axioms ScottishTwentyFive.Eventual.regular_test_extension
#print axioms ScottishTwentyFive.Eventual.Scalar.reflect_finite
#print axioms ScottishTwentyFive.Eventual.Geometric.geometric_test
#print axioms ScottishTwentyFive.Eventual.Geometric.geometric_iff
#print axioms ScottishTwentyFive.Eventual.Geometric.limit_iff
#print axioms ScottishTwentyFive.Eventual.Geometric.closure_reduction
#print axioms ScottishTwentyFive.Eventual.Geometric.closure_test
#print axioms ScottishTwentyFive.Eventual.Geometric.criterion_of_algebraically_closed
#print axioms ScottishTwentyFive.Eventual.finite_coordinate_test
#print axioms ScottishTwentyFive.Eventual.uniform_precision
#print axioms ScottishTwentyFive.Eventual.Digits.of_formal_step
#print axioms ScottishTwentyFive.Eventual.Formal.bounded
#print axioms ScottishTwentyFive.Eventual.Formal.polynomial_test
#print axioms ScottishTwentyFive.Eventual.Formal.regular_test
#print axioms ScottishTwentyFive.Eventual.Formal.stopping
#print axioms ScottishTwentyFive.Eventual.Formal.polynomial_extension
#print axioms ScottishTwentyFive.Eventual.Formal.image
#print axioms ScottishTwentyFive.Eventual.Formal.finite_iff
#print axioms ScottishTwentyFive.Eventual.Formal.generic_iff
#print axioms ScottishTwentyFive.Eventual.Formal.generic_test
#print axioms ScottishTwentyFive.Eventual.Formal.affinoid_iterate
#print axioms ScottishTwentyFive.Eventual.Formal.condition_iterate
#print axioms ScottishTwentyFive.Eventual.Formal.polynomial_only
#print axioms ScottishTwentyFive.Eventual.Formal.scalar_iff
#print axioms ScottishTwentyFive.Eventual.Formal.polynomial_only_extension
#print axioms ScottishTwentyFive.Eventual.EqualChar.cancel
#print axioms ScottishTwentyFive.Eventual.EqualChar.height
#print axioms ScottishTwentyFive.Eventual.EqualChar.uniform_of_basis
#print axioms ScottishTwentyFive.Eventual.EqualChar.affinoid_iff_of_basis
#print axioms ScottishTwentyFive.Eventual.EqualChar.degree_fraction
#print axioms ScottishTwentyFive.Eventual.EqualChar.finite
#print axioms ScottishTwentyFive.Eventual.EqualChar.comparison
#print axioms ScottishTwentyFive.Eventual.EqualChar.coordinates
#print axioms ScottishTwentyFive.Eventual.EqualChar.domain_uniform
#print axioms ScottishTwentyFive.Eventual.EqualChar.domain_iff
#print axioms ScottishTwentyFive.Eventual.EqualChar.component_uniform
#print axioms ScottishTwentyFive.Eventual.EqualChar.reduced_uniform
#print axioms ScottishTwentyFive.Eventual.EqualChar.reduced_iff
#print axioms ScottishTwentyFive.Eventual.EqualChar.affinoid_iff
#print axioms ScottishTwentyFive.Eventual.Stable.pullback
#print axioms ScottishTwentyFive.Eventual.Stable.domain
#print axioms ScottishTwentyFive.Eventual.Stable.glue
#print axioms ScottishTwentyFive.Eventual.Stable.integral_lifts
#print axioms ScottishTwentyFive.Eventual.Stable.criterion_of_ranks
#print axioms ScottishTwentyFive.Eventual.Stable.spectral_eq
#print axioms ScottishTwentyFive.Eventual.Stable.ranks
#print axioms ScottishTwentyFive.Eventual.Stable.criterion_of_gauss
#print axioms ScottishTwentyFive.Eventual.Stable.power_finite
#print axioms ScottishTwentyFive.Eventual.Stable.solve
#print axioms ScottishTwentyFive.Eventual.Stable.solve_poly
#print axioms ScottishTwentyFive.Eventual.Stable.extend_row
#print axioms ScottishTwentyFive.Eventual.Stable.matrix_left
#print axioms ScottishTwentyFive.Eventual.Stable.unitBasis_of_degree_unit
#print axioms ScottishTwentyFive.Eventual.Stable.trace_far
#print axioms ScottishTwentyFive.Eventual.Stable.unitBasis_of_far
#print axioms ScottishTwentyFive.Eventual.Stable.UnitBasis.trans
#print axioms ScottishTwentyFive.Eventual.Stable.UnitBasis.of_tower
#print axioms ScottishTwentyFive.Eventual.Stable.KummerStep.of_prime_power
#print axioms ScottishTwentyFive.Eventual.Stable.KummerStep.orthonormal
#print axioms ScottishTwentyFive.Eventual.Stable.unit_coordinates
#print axioms ScottishTwentyFive.Eventual.Stable.gauss_scalar
#print axioms ScottishTwentyFive.Eventual.Stable.gauss_field
#print axioms ScottishTwentyFive.Eventual.Stable.component_le
#print axioms ScottishTwentyFive.Eventual.Stable.component_bound
#print axioms ScottishTwentyFive.Eventual.Stable.pi_basis
#print axioms ScottishTwentyFive.Eventual.Stable.dense_tmul
#print axioms ScottishTwentyFive.Eventual.Stable.descend_separable
#print axioms ScottishTwentyFive.Eventual.Stable.descend_orthonormal
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.detect
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.attain
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.witness
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.Gauss.root
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.Gauss.split
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.Gauss.system
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.dual
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.orthogonal
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.Gauss.detect
#print axioms ScottishTwentyFive.Eventual.Stable.Kummer.Gauss.solver
#print axioms ScottishTwentyFive.Eventual.Stable.kummerStep_of_solver
#print axioms ScottishTwentyFive.Eventual.Stable.gauss_of_kummer
#print axioms ScottishTwentyFive.Eventual.Stable.gauss_stable
#print axioms ScottishTwentyFive.Eventual.Stable.affinoid_iff
#print axioms ScottishTwentyFive.Eventual.Local.eventual_generic
#print axioms ScottishTwentyFive.Eventual.Local.path_image
#print axioms ScottishTwentyFive.Eventual.Local.generic_path
#print axioms ScottishTwentyFive.Eventual.Local.rank_bound
#print axioms ScottishTwentyFive.Eventual.Local.fraction_root
#print axioms ScottishTwentyFive.Eventual.Local.of_generic_powers
#print axioms ScottishTwentyFive.Eventual.Local.of_path_powers
#print axioms ScottishTwentyFive.Eventual.Local.replace_section
#print axioms ScottishTwentyFive.Eventual.Local.LocallyDense.path_powers
#print axioms ScottishTwentyFive.Eventual.Local.path_iff
#print axioms ScottishTwentyFive.Eventual.Local.local_iff
#print axioms ScottishTwentyFive.Eventual.Local.local_iff_global
#print axioms ScottishTwentyFive.Eventual.Local.dense_fractions
#print axioms ScottishTwentyFive.Eventual.Local.pathPowers_of_residues
#print axioms ScottishTwentyFive.Eventual.Local.perfectoid_residue
#print axioms ScottishTwentyFive.Eventual.Local.pathPowers_of_rank_one
#print axioms ScottishTwentyFive.Eventual.Local.lift_generic_rank_one
#print axioms ScottishTwentyFive.Eventual.Local.residues_iff
#print axioms ScottishTwentyFive.Eventual.Local.image_residues_iff
#print axioms ScottishTwentyFive.Eventual.Local.generic_family
#print axioms ScottishTwentyFive.Eventual.Local.finite_residues_iff
#print axioms ScottishTwentyFive.Eventual.Model.extend
#print axioms ScottishTwentyFive.Eventual.Model.sectionMap_closed
#print axioms ScottishTwentyFive.Eventual.Model.global_lift
#print axioms ScottishTwentyFive.Eventual.Model.comparison
#print axioms ScottishTwentyFive.Eventual.Model.of_affinoid
#print axioms ScottishTwentyFive.Eventual.Model.path_powers
#print axioms ScottishTwentyFive.Eventual.Model.perfectoid_iff
#print axioms ScottishTwentyFive.Eventual.Model.local_iff_dense
#print axioms ScottishTwentyFive.Eventual.Model.dense_levels
#print axioms ScottishTwentyFive.Eventual.Model.residue_power
#print axioms ScottishTwentyFive.Eventual.Model.rank_iff
#print axioms ScottishTwentyFive.Eventual.Model.residues_iff
#print axioms ScottishTwentyFive.Eventual.Model.chart_open_immersion
#print axioms ScottishTwentyFive.Eventual.Model.comparison_of_atlas
#print axioms ScottishTwentyFive.Eventual.Model.perfect_atlas_affinoid
#print axioms ScottishTwentyFive.Eventual.Model.atlas_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.PathCone.restrict_return
#print axioms ScottishTwentyFive.Eventual.Rigid.ReturnChart.criterion
#print axioms ScottishTwentyFive.Eventual.Rigid.periodic_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.periodic
#print axioms ScottishTwentyFive.Eventual.Rigid.perfectAt_open
#print axioms ScottishTwentyFive.Eventual.Rigid.space_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.periodic_perfectoid_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.ReturnChart.global_of_perfectoid
#print axioms ScottishTwentyFive.Eventual.Rigid.StableCover.basis
#print axioms ScottishTwentyFive.Eventual.Rigid.PerfectCover.space
#print axioms ScottishTwentyFive.Eventual.Rigid.tilde_cover_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.stable_tilde_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.perfect_basis
#print axioms ScottishTwentyFive.Eventual.Rigid.perfect_cover_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.tilde_space_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.pb_rank
#print axioms ScottishTwentyFive.Eventual.Rigid.uniform_dense
#print axioms ScottishTwentyFive.Eventual.Rigid.section_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.rank_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.power_cover_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.tilde_power_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.space_power_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.parameter_all
#print axioms ScottishTwentyFive.Eventual.Rigid.simultaneous
#print axioms ScottishTwentyFive.Eventual.Rigid.uniform_iff_small
#print axioms ScottishTwentyFive.Eventual.Rigid.path_iff_perfectoid
#print axioms ScottishTwentyFive.Eventual.Rigid.tilde_path_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.space_path_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.extend_joint
#print axioms ScottishTwentyFive.Eventual.Rigid.joint_mem
#print axioms ScottishTwentyFive.Eventual.Rigid.joint_plus
#print axioms ScottishTwentyFive.Eventual.Rigid.joint_parameter
#print axioms ScottishTwentyFive.Eventual.Rigid.weak_lift
#print axioms ScottishTwentyFive.Eventual.Rigid.dense_unique
#print axioms ScottishTwentyFive.Eventual.Rigid.common_unique
#print axioms ScottishTwentyFive.Eventual.Rigid.TildeCover.unique
#print axioms ScottishTwentyFive.Eventual.Rigid.stage_refinement
#print axioms ScottishTwentyFive.Eventual.Rigid.maps_levels
#print axioms ScottishTwentyFive.Eventual.Rigid.overlap_general
#print axioms ScottishTwentyFive.Eventual.Rigid.dense_lift
#print axioms ScottishTwentyFive.Eventual.Rigid.glue_paths
#print axioms ScottishTwentyFive.Eventual.Rigid.PathAtlas.adic_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.affine_charts_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.realize_charts
#print axioms ScottishTwentyFive.Eventual.Rigid.perfect_tilde_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.analytic_tilde_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.perfect_tilde_universal
#print axioms ScottishTwentyFive.Eventual.Rigid.perfect_tilde_unique
#print axioms ScottishTwentyFive.Eventual.Rigid.lone_path_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.uniform_local_paths_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.analytic_uniform_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.universal_uniform_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.UniformBasis.universal
#print axioms ScottishTwentyFive.Eventual.Rigid.UniformBasis.unique
#print axioms ScottishTwentyFive.Eventual.Rigid.UniformBasis.compare
#print axioms ScottishTwentyFive.Eventual.Rigid.StableCover.perfect_iff_exists
#print axioms ScottishTwentyFive.Eventual.Rigid.StableOpens.basis
#print axioms ScottishTwentyFive.Eventual.Rigid.StableOpens.universal
#print axioms ScottishTwentyFive.Eventual.Rigid.StableOpens.perfect_iff_exists
#print axioms ScottishTwentyFive.Eventual.Rigid.StableOpens.perfect_iff_local
#print axioms ScottishTwentyFive.Eventual.Rigid.HasParameters.of_field
#print axioms ScottishTwentyFive.Eventual.Rigid.towerCover_of_pullback
#print axioms ScottishTwentyFive.Eventual.Rigid.chart_iff_finite
#print axioms ScottishTwentyFive.Eventual.Rigid.window_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.good_everywhere
#print axioms ScottishTwentyFive.Eventual.Rigid.finite_windows_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.model_iff_windows
#print axioms ScottishTwentyFive.Eventual.Rigid.field_windows_iff
#print axioms ScottishTwentyFive.Eventual.Rigid.field_finite_iff
#print axioms ScottishTwentyFive.Eventual.Varying.perfectoid_iff_finite
#print axioms ScottishTwentyFive.Eventual.Varying.adic_chart
#print axioms ScottishThirty.Rational.Bounds.nonnoetherian_stalk
#print axioms ScottishThirty.Coordinates.not_uniform_of_isometry
#print axioms LocalPerfectoid.ScottishBook.problem32_polyradius
#print axioms LocalPerfectoid.ScottishBook.problem32_split_descent
#print axioms LocalPerfectoid.ScottishBook.problem32_any_radius
#print axioms ScottishBook.Question32.anyRadius
#print axioms ScottishNine.perfect_etale
#print axioms ScottishNine.problem9_perfect_ascent
#print axioms ScottishNine.problem9_perfect_retract
#print axioms ScottishNine.Branch.weights
#print axioms ScottishNine.Branch.inverse_mul
#print axioms ScottishNine.Branch.project_map
#print axioms ScottishNine.Branch.product_eq
#print axioms ScottishNine.Branch.root_bound
#print axioms ScottishNine.Branch.simple_root_bound
#print axioms ScottishNine.Branch.inducing_linear
#print axioms ScottishNine.Branch.closed_linear
#print axioms ScottishNine.Branch.uniform_cut
#print axioms ScottishNine.Branch.branch_cut
#print axioms ScottishNine.Branch.uniform_simple_root_chart
#print axioms ScottishNine.Branch.uniform_insert_fraction
#print axioms ScottishNine.Branch.uniform_family
#print axioms ScottishNine.Branch.mobius
#print axioms ScottishNine.Branch.affine
#print axioms ScottishNine.Branch.denominator_cut
#print axioms ScottishNine.Branch.numerator_cut
#print axioms ScottishNine.Perturb.fibre
#print axioms ScottishNine.Perturb.relation
#print axioms ScottishNine.Perturb.spread_fibre
#print axioms ScottishNine.Branch.neighbourhood
#print axioms ScottishNine.Branch.normalize
#print axioms ScottishNine.Laurent.strict_of_complete
#print axioms ScottishNine.Laurent.StrictCut.series
#print axioms ScottishNine.Laurent.StrictCut.graph
#print axioms ScottishNine.Laurent.StrictCut.branch
#print axioms ScottishNine.Laurent.uniform_completion
#print axioms ScottishNine.Branch.graph_steps
#print axioms ScottishNine.Branch.Steps.binary
#print axioms ScottishNine.Branch.etale_neighbourhood
#print axioms ScottishNine.Branch.realize
#print axioms ScottishNine.Branch.Graph.localization
#print axioms ScottishNine.Branch.Graph.stable_of_steps
#print axioms ScottishNine.LaurentTree.tree
#print axioms ScottishNine.LaurentTree.global
#print axioms ScottishNine.Laurent.strict_tensor
#print axioms ScottishNine.Laurent.laurent_surjective
#print axioms ScottishNine.Laurent.exists_laurent
#print axioms ScottishNine.Branch.BaseSteps.descend
#print axioms ScottishNine.Branch.local_over
#print axioms ScottishNine.Branch.global_steps
#print axioms ScottishNine.completed_finite_etale
#print axioms ScottishNine.stablyUniform_finite_etale_complete
#print axioms ScottishNine.stablyUniform_finite_etale
#print axioms ScottishNine.problem9_tate_ascent
#print axioms ScottishNine.problem9_tate_iff
#print axioms ScottishBook.Question09.tate
#print axioms ScottishThirty.Graph.Ordinary.result
#print axioms ScottishThirty.Graph.Ordinary.nonuniform
#print axioms ScottishThirty.Radii.irrational_b
#print axioms ScottishThirty.Radii.summable_defect
#print axioms ScottishThirty.Radii.cut
#print axioms ScottishThirty.Radii.dominant_packet
#print axioms ScottishThirty.Correction.uniform_term
#print axioms ScottishThirty.Correction.grouped_expansion
#print axioms ScottishThirty.Annulus.annulus_expansion
#print axioms ScottishThirty.Annulus.ev_inj
#print axioms ScottishThirty.Annulus.norm_product_all
#print axioms ScottishThirty.Graph.Ambient.coeff_pow
#print axioms ScottishThirty.Graph.Interval.noetherian_of_scalar
#print axioms ScottishThirty.Annulus.interval_closed_mul
#print axioms ScottishThirty.Annulus.equation_iff
#print axioms ScottishThirty.Annulus.global_piece
#print axioms ScottishThirty.Annulus.pieces_isometry
#print axioms ScottishThirty.Annulus.pieces_glue
#print axioms ScottishThirty.Annulus.closed_mul
#print axioms ScottishThirty.Annulus.example_at_prime
#print axioms ScottishThirty.Annulus.support
#print axioms ScottishThirty.Annulus.associated_stalk
#print axioms ScottishThirty.Annulus.corrected_bounds
#print axioms ScottishThirty.Annulus.scalar_dense
#print axioms ScottishThirty.Annulus.rational_endpoints
#print axioms ScottishThirty.Annulus.noetherian_piece
#print axioms ScottishThirty.Graph.Interval.difference_of_step
#print axioms ScottishThirty.Annulus.one_step
#print axioms ScottishThirty.Annulus.difference
#print axioms ScottishThirty.Annulus.rational_cut
#print axioms ScottishThirty.Annulus.integral_generators
#print axioms ScottishThirty.Annulus.integral_poly_dense
#print axioms ScottishThirty.Annulus.noetherian_integral_ordinary
#print axioms ScottishThirty.Annulus.strongly_noetherian_ordinary
#print axioms ScottishThirty.Annulus.strongly_noetherian_piece
#print axioms ScottishThirty.Annulus.strongly_noetherian_overlap
#print axioms ScottishThirty.Annulus.unit_near_irrational
#print axioms ScottishThirty.Annulus.finite_nonunits
#print axioms ScottishThirty.Annulus.finite_unit_test
#print axioms ScottishThirty.Patching.Cut.separate
#print axioms ScottishThirty.Patching.Cut.noetherian_of_unit
#print axioms ScottishThirty.Radii.patch_intervals
#print axioms ScottishThirty.Annulus.piece_noetherian
#print axioms ScottishThirty.Annulus.noetherian
#print axioms ScottishThirty.Annulus.noetherian_example
#print axioms ScottishThirty.Annulus.Scalars.isometry_piece
#print axioms ScottishThirty.Annulus.rational_bound
#print axioms ScottishThirty.Patching.Cut.completed
#print axioms ScottishThirty.Annulus.gauss_endpoints
#print axioms ScottishThirty.Annulus.rational_series_noetherian
#print axioms ScottishThirty.Graph.Interval.series_noetherian_of_principal
#print axioms ScottishThirty.Patching.Restricted.strongly_iff_series
#print axioms ScottishThirty.Annulus.frobenius_estimate
#print axioms ScottishThirty.Annulus.normalize_family
#print axioms ScottishThirty.Weierstrass.finite_of_pow
#print axioms ScottishThirty.Annulus.near_irrational
#print axioms ScottishThirty.Annulus.piece_series_noetherian
#print axioms ScottishThirty.Annulus.strong_piece
#print axioms ScottishThirty.Annulus.strongly_noetherian
#print axioms ScottishThirty.Annulus.strong_example
#print axioms ScottishThirty.ring_sheaf
#print axioms ScottishThirty.Annulus.rank_one
#print axioms ScottishThirty.Annulus.analytic_stalk
#print axioms ScottishThirty.Annulus.affinoid_stalk
#print axioms ScottishThirty.Annulus.adic_counterexample
#print axioms ScottishThirty.Annulus.ordinary_dimension
#print axioms ScottishThirty.Annulus.ordinary_dimension_eq
#print axioms ScottishThirty.Annulus.not_field
#print axioms ScottishThirty.Graph.Interval.artinian_mod_of_dimension
#print axioms ScottishThirty.Annulus.artinian_principal
#print axioms ScottishThirty.Annulus.artinian_quotient
#print axioms ScottishThirty.Annulus.dimension
#print axioms ScottishThirty.Graph.Ambient.prod_top
#print axioms ScottishThirty.Graph.Inputs.germs
#print axioms ScottishThirty.Graph.Ambient.products
#print axioms ScottishThirty.Evaluator.stalk_valuation
#print axioms ScottishThirty.Evaluator.isLocalHom
#print axioms ScottishThirty.cotangent_independent
#print axioms ScottishThirty.aleph0_le_cotangentRank
#print axioms ScottishThirty.cotangentRank_le_aleph0
#print axioms ScottishThirty.ringKrullDim_eq_zero_of_maximal_pow
#print axioms ScottishThirty.Graph.Inputs.large_stalk
#print axioms ScottishThirty.Patching.extend_of_chart_bound
#print axioms ScottishThirty.Annulus.outer_bounds
#print axioms ScottishThirty.Annulus.outerKernel_generated
#print axioms ScottishThirty.Annulus.outerKernel_pow
#print axioms ScottishThirty.Annulus.outerKernel_nilpotent
#print axioms ScottishThirty.Annulus.outer_dense
#print axioms ScottishThirty.Annulus.outer_extension
#print axioms ScottishThirty.factor_of_bounded
#print axioms ScottishThirty.Factors.eval
#print axioms ScottishThirty.factor_germ
#print axioms ScottishThirty.Annulus.outer_representative
#print axioms ScottishThirty.Annulus.model_of_factors
#print axioms ScottishThirty.Annulus.kernel_generators
#print axioms ScottishThirty.Annulus.outer_factors
#print axioms ScottishThirty.Annulus.stalk_model
#print axioms ScottishThirty.Annulus.stalk_structure
#print axioms ScottishBook.Question30.counterexample
#print axioms ScottishThirtyNine.Charts.reesEquiv
#print axioms ScottishThirtyNine.Charts.alternating_iff
#print axioms ScottishThirtyNine.Charts.denominatorEquiv
#print axioms ScottishThirtyNine.Charts.naturality
#print axioms ScottishThirtyNine.Charts.annihilation_iff
#print axioms ScottishThirtyNine.Charts.level_finitePresentation
#print axioms ScottishThirtyNine.Charts.one_implies_chart
#print axioms ScottishThirtyNine.Charts.chart_iff_one
#print axioms ScottishThirtyNine.Charts.integral_criterion
#print axioms ScottishThirtyNine.Charts.collect
#print axioms ScottishThirtyNine.Charts.point_iff_one
#print axioms ScottishThirtyNine.Charts.point_iff_equations
#print axioms ScottishThirtyNine.Charts.bounded_iff
#print axioms ScottishThirtyNine.Charts.Center.continuous_point
#print axioms ScottishThirtyNine.Charts.Center.realize_prime
#print axioms ScottishThirtyNine.Charts.Center.range_point
#print axioms ScottishThirtyNine.Charts.Center.cover
#print axioms ScottishThirtyNine.Charts.Center.rational_eq_domain
#print axioms ScottishThirtyNine.Charts.Center.domain_tuple
#print axioms ScottishThirtyNine.Charts.Center.domain_product
#print axioms ScottishThirtyNine.Charts.Center.chart_range
#print axioms ScottishThirtyNine.Charts.Center.comap_face_point
#print axioms ScottishThirtyNine.Charts.Center.comap_project_point
#print axioms ScottishThirtyNine.Charts.Global.represents
#print axioms ScottishThirtyNine.Charts.Global.section_unique
#print axioms ScottishThirtyNine.Charts.Global.scalar_unique
#print axioms ScottishThirtyNine.Charts.Global.integral_iff
#print axioms ScottishThirtyNine.Charts.Global.of_integral
#print axioms ScottishThirtyNine.Charts.Global.toGlobal_injective
#print axioms ScottishThirtyNine.Charts.Global.toGlobal_natural
#print axioms ScottishThirtyNine.Charts.Global.toGlobal_surjective
#print axioms ScottishThirtyNine.Charts.level_annihilator
#print axioms ScottishThirtyNine.Charts.chart_torsion
#print axioms ScottishThirtyNine.Charts.ComparisonData.transfer
#print axioms ScottishThirtyNine.Charts.bounded_iff_of_reduction
#print axioms ScottishThirtyNine.Charts.Center.Index.overlap_open
#print axioms ScottishThirtyNine.Charts.Center.limitHomeomorph
#print axioms ScottishThirtyNine.Charts.Center.simultaneous_stage
#print axioms ScottishThirtyNine.Charts.Center.product_refinement
#print axioms ScottishThirtyNine.Charts.Center.chart_mod_surjective
#print axioms ScottishThirtyNine.Charts.Center.chart_dvd_iff
#print axioms ScottishThirtyNine.Charts.Center.localPlus_natural
#print axioms ScottishThirtyNine.Charts.Center.local_dvd_iff
#print axioms ScottishThirtyNine.Charts.Center.local_mod_surjective
#print axioms ScottishThirtyNine.Transfer.integral_range
#print axioms ScottishThirtyNine.Transfer.sheaf_integral
#print axioms ScottishThirtyNine.Transfer.integral_stages
#print axioms ScottishThirtyNine.Transfer.pull_integral
#print axioms ScottishThirtyNine.Charts.Intrinsic.eval_scaled
#print axioms ScottishThirtyNine.Charts.Intrinsic.unit_reverse
#print axioms ScottishThirtyNine.Charts.Intrinsic.interpolate
#print axioms ScottishThirtyNine.Charts.Intrinsic.coeff_bound
#print axioms ScottishThirtyNine.Charts.Intrinsic.unitBound_iff
#print axioms ScottishThirtyNine.Charts.Affinoid.exists_isolated_powerBounded
#print axioms ScottishThirtyNine.Charts.Isolated.annihilates
#print axioms ScottishThirtyNine.Charts.Intrinsic.projected_model
#print axioms ScottishThirtyNine.Charts.Intrinsic.model_test
#print axioms ScottishThirtyNine.Charts.Intrinsic.unitTest_iff
#print axioms ScottishThirtyNine.Charts.Intrinsic.bounded_iff
#print axioms ScottishThirtyNine.Charts.Intrinsic.Model.map
#print axioms ScottishThirtyNine.Charts.Change.unitTest_iso
#print axioms ScottishBook.Question39.ring_criterion
#print axioms ScottishBook.Question39.criterion_congr
#print axioms ScottishBook.Question39.intrinsic
#print axioms ScottishThirtyNine.Charts.Change.raw_iff
#print axioms ScottishThirtyNine.Charts.Change.test_iff
#print axioms ScottishThirtyNine.Charts.Change.stable_list
#print axioms ScottishThirtyNine.Charts.Change.change_layer
#print axioms ScottishThirtyNine.Charts.Change.point_transfer
#print axioms ScottishThirtyNine.Charts.Change.exists_power_iff
#print axioms ScottishThirtyNine.Charts.Change.unitTest_iff
#print axioms ScottishThirtyNine.Charts.Change.unitEquations_iff
#print axioms ScottishThirtyNine.Charts.pair_iff_unitTest
#print axioms ScottishThirtyNine.Charts.pair_iff_unitEquations
#print axioms ScottishThirtyNine.Charts.pair_independent
#print axioms ScottishThirtyNine.Charts.Affinoid.plus_iff_equations
#print axioms ScottishThirtyNine.Charts.Affinoid.equations_of_bound
#print axioms ScottishThirtyNine.Charts.Affinoid.bound_of_equations
#print axioms ScottishThirtyNine.Charts.Affinoid.canonical_iff_equations
#print axioms ScottishThirtyNine.Charts.Thick.analytic_zero
#print axioms ScottishThirtyNine.Charts.Thick.analytic_smul
#print axioms ScottishThirtyNine.Charts.Thick.analytic_surjective
#print axioms ScottishThirtyNine.Charts.Thick.analytic_pull
#print axioms ScottishThirtyNine.Charts.Thick.analytic_reduce_zero
#print axioms ScottishThirtyNine.Charts.Thick.range_iff_point
#print axioms ScottishThirtyNine.Charts.adic_iff_point
#print axioms ScottishThirtyNine.Charts.adic_iff_equations
#print axioms ScottishThirtyNine.Charts.presentation_iff_equations
#print axioms ScottishThirtyNine.Charts.Affinoid.coherent
#print axioms ScottishThirtyNine.Charts.Affinoid.isSheaf
#print axioms ScottishThirtyNine.Charts.Affinoid.closure_model
#print axioms ScottishThirtyNine.Charts.Affinoid.spa_model
#print axioms ScottishThirtyNine.Charts.Affinoid.exists_model
#print axioms ScottishThirtyNine.Charts.Affinoid.power_iff_equations
#print axioms ScottishThirtyNine.Charts.Affinoid.bounded_iff_equations
#print axioms ScottishThirtyNine.Charts.Center.Fibre.affineComparison
#print axioms ScottishThirtyNine.Charts.Center.Fibre.acyclic_chart
#print axioms ScottishThirtyNine.Charts.Center.Fibre.acyclic_intersection
#print axioms ScottishThirtyNine.Charts.Center.Fibre.globalChartIso_eval
#print axioms ScottishThirtyNine.Charts.Center.Fibre.power_isHomeomorph
#print axioms ScottishThirtyNine.Charts.Center.Fibre.power_sectionTransition
#print axioms ScottishThirtyNine.Charts.Center.Fibre.Tuple.tuple_bijective
#print axioms ScottishThirtyNine.Charts.Center.Fibre.Tuple.equiv
#print axioms ScottishThirtyNine.Charts.Center.Fibre.Tuple.equiv_pull
#print axioms ScottishThirtyNine.Charts.Center.Fibre.Tuple.test_iff_arrays
#print axioms ScottishThirtyNine.Charts.power_iff_arrays
#print axioms ScottishThirtyNine.Charts.bounded_iff_arrays
#print axioms ScottishThirtyNine.Charts.vanishes_of_restrict
#print axioms ScottishThirtyNine.Charts.Thick.pullClasses_assoc
#print axioms ScottishThirtyNine.Charts.Thick.integral_lift
#print axioms ScottishThirtyNine.Charts.Thick.point_iff_lift
#print axioms ScottishThirtyNine.Charts.Thick.point_iff_weak_lift
#print axioms ScottishThirtyNine.Charts.Center.Fibre.Tuple.whole_reduceClass
#print axioms ScottishThirtyNine.Charts.Integral.toZero_extend_one
#print axioms ScottishThirtyNine.Charts.Integral.lift_iff_thicken
#print axioms ScottishThirtyNine.Charts.Integral.bounded_iff_vanish
#print axioms ScottishThirtyNine.Charts.Integral.range_iff_single
#print axioms ScottishThirtyNine.Charts.Integral.modMult_germ
#print axioms ScottishThirtyNine.Charts.Center.Fibre.dies_iff
#print axioms ScottishThirtyNine.Charts.Center.Fibre.analyticMap_mult
#print axioms ScottishThirtyNine.Charts.Center.Fibre.whole_constant
#print axioms ScottishThirtyNine.Charts.Center.Fibre.range_iff_test
#print axioms ScottishThirtyNine.Charts.Center.Fibre.common_power
#print axioms ScottishThirtyNine.Charts.Center.Fibre.bounded_iff
#print axioms ScottishThirtyNine.Charts.Ordered.SectionsIso.sheafEquiv
#print axioms ScottishThirtyNine.Charts.Ordered.SectionsIso.sheafEquiv_smul
#print axioms ScottishThirtyNine.Charts.Ordered.SectionsIso.sheafEquiv_restrict
#print axioms ScottishThirtyNine.Inverse.Leray.natural
#print axioms ScottishThirtyNine.Charts.Thick.DD
#print axioms ScottishThirtyNine.Charts.Thick.pull_D
#print axioms ScottishThirtyNine.Charts.Thick.SectionsIso.sheafEquiv
#print axioms ScottishThirtyNine.Charts.Thick.SectionsIso.sheafEquiv_smul
#print axioms ScottishThirtyNine.Charts.Thick.SectionsIso.sheafEquiv_restrict
#print axioms ScottishThirtyNine.Charts.Thick.SectionsIso.sheafEquiv_constant
#print axioms ScottishThirtyNine.Charts.Center.chartPlus_fraction_section
#print axioms ScottishThirtyNine.Charts.Center.Fibre.additiveStalkIso
#print axioms ScottishThirtyNine.Charts.Center.Fibre.stalkIso
#print axioms ScottishThirtyNine.Charts.Center.Fibre.coefficients
#print axioms ScottishThirtyNine.Charts.Center.Fibre.coefficients_section
#print axioms ScottishThirtyNine.Charts.Center.Fibre.toPlus_unique
#print axioms ScottishThirtyNine.Charts.Center.Fibre.toTarget_chart
#print axioms ScottishThirtyNine.Charts.Center.Fibre.toTarget_surjective
#print axioms ScottishThirtyNine.Charts.Center.Fibre.toTarget_zero
#print axioms ScottishThirtyNine.Charts.Center.Fibre.analyticMap
#print axioms ScottishThirtyNine.Charts.Center.Fibre.analyticMap_germ
#print axioms ScottishThirtyNine.Charts.Center.Fibre.germ_lift
#print axioms ScottishThirtyNine.Charts.Center.Fibre.germ_kernel
#print axioms ScottishThirtyNine.Charts.Center.Fibre.comparison_bijective
#print axioms ScottishThirtyNine.Charts.Center.Fibre.comparisonEquiv
#print axioms ScottishThirtyNine.Charts.Center.Fibre.comparisonEquiv_of
#print axioms ScottishThirtyNine.Charts.Center.Fibre.projections
#print axioms ScottishThirtyNine.Continuity.Coefficients.stages
#print axioms ScottishThirtyNine.Continuity.Coefficients.kernel_zero
#print axioms ScottishThirtyNine.Continuity.Coefficients.lift_zero
#print axioms ScottishThirtyNine.Continuity.Coefficients.continuity
#print axioms ScottishThirtyNine.Inverse.whole_connect
#print axioms ScottishThirtyNine.Inverse.integral_bijective
#print axioms ScottishThirtyNine.GermMap.induced_glue
#print axioms ScottishThirtyNine.GermMap.glue_comp_of_eq
#print axioms ScottishThirtyNine.Charts.Center.Fibre.spectral_stage
#print axioms ScottishThirtyNine.Charts.Center.Fibre.transition_spectral
#print axioms ScottishThirtyNine.Charts.Center.Fibre.isLimit
#print axioms ScottishThirtyNine.Charts.Center.Fibre.thick_openEmbedding
#print axioms ScottishThirtyNine.Charts.Center.Fibre.descend_opens
#print axioms ScottishThirtyNine.Charts.Integral.mult_shortExact
#print axioms ScottishThirtyNine.Charts.Integral.quotientColimitIso
#print axioms ScottishThirtyNine.Charts.Integral.bounded_iff_lift
#print axioms ScottishThirtyNine.Charts.Integral.first_iff
#print axioms ScottishThirtyNine.Continuity.Comparison.bijective
#print axioms ScottishThirtyNine.Continuity.globalEquiv
#print axioms ScottishThirtyNine.Continuity.Stages.system
#print axioms ScottishThirtyNine.Continuity.Stages.Cocone.global_comparison
#print axioms ScottishThirtyNine.Continuity.stageOpen_factor
#print axioms ScottishThirtyNine.Charts.Center.Fibre.eventually_descends
#print axioms ScottishThirtyNine.Inverse.pull_boundary
#print axioms ScottishThirtyNine.Inverse.pull_comp_of_eq
#print axioms ScottishThirtyNine.Inverse.pull_top
#print axioms ScottishThirtyNine.Continuity.Coefficients.family
#print axioms ScottishThirtyNine.Charts.Center.Stage.stalkIso
#print axioms ScottishThirtyNine.Charts.Center.Stage.stalkAddIsColimit
#print axioms ScottishThirtyNine.Mayer.local_zero
#print axioms ScottishThirtyNine.Mayer.exists_boundary
#print axioms ScottishThirtyNine.Mayer.killed_union
#print axioms ScottishThirtyNine.Mayer.torsion
#print axioms ScottishThirtyNine.Laurent.branch_sections
#print axioms ScottishThirtyNine.Mayer.spa_torsion
#print axioms ScottishThirtyNine.Charts.Integral.clear
#print axioms ScottishThirtyNine.Charts.Integral.split
#print axioms ScottishThirtyNine.Charts.Integral.torsion
#print axioms ScottishThirtyNine.Charts.Integral.power_torsion
#print axioms ScottishThirtyNine.Charts.Integral.stronglyNoetherian_torsion
#print axioms ScottishThirtyNine.Charts.Integral.toZero_injective
#print axioms ScottishThirtyNine.Charts.Integral.toZero_natural
#print axioms ScottishThirtyNine.Charts.Integral.toZero_surjective
#print axioms LocalPerfectoid.ScottishBook.problem32_graded
#print axioms ScottishThirtyTwo.Weighted.Series.split
#print axioms LocalPerfectoid.ScottishBook.problem36_zero_limit
#print axioms ScottishBookTame.PowerSubstitution.exists_continuous
#print axioms ScottishBookTame.bad_dense
#print axioms ScottishBookTame.algebraic_isometry
#print axioms ScottishBookTame.isometry_of_limit
#print axioms ScottishBookTame.Escape.move
#print axioms ScottishBookTame.Escape.avoid
#print axioms ScottishBookTame.Escape.Stage.successor
#print axioms ScottishBookTame.proper_isometry
#print axioms ScottishBookTame.proper_dense
#print axioms ScottishBookTame.distance_large
#print axioms ScottishBookTame.distance_supremum
#print axioms LocalPerfectoid.ScottishBook.problem36_proper
#print axioms LocalPerfectoid.ScottishBook.problem36_bad_dense
#print axioms LocalPerfectoid.ScottishBook.problem36_supremum
#print axioms ScottishThirtyNine.product_level_one
