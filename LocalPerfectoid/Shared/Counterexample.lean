module

public import LocalPerfectoid.Shared.InnerCharts
public import LocalPerfectoid.Shared.OuterCharts
public import LocalPerfectoid.Shared.ScalarField
public import LocalPerfectoid.Shared.SparseAmbient
public import LocalPerfectoid.Shared.AllPrimes

/-!
# A uniform, locally perfectoid Tate ring which is not perfectoid

The construction works in every prime characteristic. The coefficient field
and the completed ambient Gauss field are constructed inside the proof. No
existence or realisability of coordinate data is assumed.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

/-- At any prime p, take the closed sparse monomial ring in the constructed
Gauss field. The three chart calculations cover the eight choices of signs. -/
theorem uniform_locally_perfectoid (p : ℕ) [Fact p.Prime] : ExistsCharExample.{0} p := by
  obtain ⟨K, _, _, _, _⟩ := exists_scalar_field p
  obtain ⟨F, _, _, _, _, A, ⟨M⟩⟩ := exists_model p K
  have := A.tate M.param
  have := A.complete
  have : CharP A.ring p := (A.ring.subtype.charP_iff A.ring.subtype_injective p).mpr inferInstance
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A.ring)
  exact M.data.toExample p P M.nil_unitW (A.uniform M.param)
    (A.not_perfectoid M.param M.gauss)
    (M.perfectoid_innerP P) (M.perfectoid_innerQ P) (M.perfectoid_outer P)

/-- No prime makes the global ring perfectoid. -/
theorem counterexample_at (p : ℕ) [Fact p.Prime] : ExistsCharExampleAllPrimes.{0} p :=
  (uniform_locally_perfectoid p).allPrimes

/-- A closed theorem with no parameters. -/
theorem counterexample : ExistsCharExampleAllPrimes.{0} 2 :=
  counterexample_at 2

end LocalPerfectoid.Sparse
