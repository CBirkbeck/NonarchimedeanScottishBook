import «Adic spaces».Comparator.Solution
import «Adic spaces».Comparator.WPSolution
import Solution
import Lean.Util.CollectAxioms

/-!
# Problem 7. A concrete witness and an axiom audit

Run this from the pinned project with its own Lean version via `Problem7/audit.sh`.
The three solution modules have distinct theorem names. Challenge modules contain
statement templates and must stay out of this file's imports.
-/

/-- The finite-jet example over ℚ((t)), with its specified maximal plus ring.
All four proofs are the Birkbeck–Torzewski library's concrete theorems. -/
theorem ScottishBook.problem7 :
    ValuationSpectrum.IsSheafyFor (FiniteJet.JetA ℚ) (FiniteJet.finiteJetPlus ℚ) ∧
    TopologicalRing.IsUniform (FiniteJet.JetA ℚ) ∧
    IsDomain (FiniteJet.JetA ℚ) ∧
    ¬ TopologicalRing.IsStablyUniform (FiniteJet.JetA ℚ) :=
  ⟨FiniteJet.finiteJet_isSheafyFor ℚ, FiniteJet.finiteJet_isUniform ℚ,
    FiniteJet.finiteJet_isDomain ℚ, FiniteJet.finiteJet_not_stablyUniform ℚ⟩

open Lean in
run_cmd do
  -- All three upstream comparator lists, then chart witnesses and the concrete pair.
  let declarations : Array Name := #[
    ``fjp_1_1_isSheafy,
    ``fjp_1_1_isUniform,
    ``fjp_1_1_isDomain,
    ``fjp_1_1_not_isNoetherianRing,
    ``fjp_1_1_powerBounded_eq_unitBall,
    ``fjp_1_1_stronglySheafy,
    ``fjp_1_1_not_isStablyUniform,
    ``fjp_1_1_powerBounded_isRingOfIntegralElements,
    ``fjp_1_1_tateExt_powerBounded_isRingOfIntegralElements,

    ``wp_8_1_isUniform,
    ``wp_8_1_isDomain,
    ``wp_8_1_not_isNoetherianRing,
    ``wp_8_1_powerBounded_eq_unitBall,
    ``wp_8_1_isSheafyComplete,
    ``wp_8_1_stronglySheafy,
    ``wp_8_1_not_isStablyUniform,
    ``wp_8_1_powerBounded_isRingOfIntegralElements,
    ``wp_8_1_shifted_powerBounded_isRingOfIntegralElements,

    ``Palomar.fjp_1_1_isSheafy,
    ``Palomar.fjp_1_1_isUniform,
    ``Palomar.fjp_1_1_isDomain,
    ``Palomar.fjp_1_1_not_isNoetherianRing,
    ``Palomar.fjp_1_1_powerBounded_eq_unitBall,
    ``Palomar.fjp_1_1_stronglySheafy,
    ``Palomar.fjp_1_1_not_isStablyUniform,
    ``Palomar.fjp_1_1_exists_ringOfIntegralElements,
    ``Palomar.fjp_1_1_tateExt_exists_ringOfIntegralElements,

    ``FiniteJetOver.chartDatum_isRational,
    ``FiniteJetOver.chartEquiv_canonicalMap_W,
    ``FiniteJetOver.not_isUniform_chart,
    ``WeightedParity.chartDatum_isRational,
    ``WeightedParity.weightedParity_chart_isDomain,
    ``WeightedParity.weightedParity_chart_not_isUniform,
    ``FiniteJet.finiteJet_structurePresheaf_isSheaf,
    ``ScottishBook.problem7]
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for decl in declarations do
    let .thmInfo info ← getConstInfo decl | throwError "{decl} is not a theorem"
    let used ← collectAxioms decl
    logInfo m!"{decl} : {info.type}\nAxioms {used}"
    for ax in used do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"Checked {declarations.size} theorems."
