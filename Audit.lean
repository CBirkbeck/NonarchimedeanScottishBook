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
