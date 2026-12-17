module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete

/-!
# The topology of the finite ramified cover in Problem 21

All instances are scoped to `ScottishTwentyOne`. The algebra has the module
topology and the additive uniformity it determines. Finite freeness gives
completeness and separation without a noetherianity assumption on the base.
-/

@[expose] public section
namespace ScottishTwentyOne
open TauCeti TauCeti.Huber Polynomial

noncomputable section

/-- Adjoin a root of degree p + 1, including over the branch locus. -/
abbrev Ramified (p : ℕ) {B : Type*} [CommRing B] (z : B) :=
  AdjoinRoot (X ^ (p + 1) - C z)

variable {B : Type*} [CommRing B] (p : ℕ) (z : B)

scoped instance ramifiedFinite : Module.Finite B (Ramified p z) :=
  (monic_X_pow_sub_C z (Nat.succ_ne_zero p)).finite_adjoinRoot

scoped instance ramifiedFree : Module.Free B (Ramified p z) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_X_pow_sub_C z (Nat.succ_ne_zero p))).basis

variable [UniformSpace B] [IsTopologicalRing B]

scoped instance ramifiedUniformSpace : UniformSpace (Ramified p z) :=
  let _ := moduleTopology B (Ramified p z)
  let _ := IsModuleTopology.isTopologicalAddGroup B (Ramified p z)
  IsTopologicalAddGroup.rightUniformSpace (Ramified p z)

scoped instance ramifiedModuleTopology : IsModuleTopology B (Ramified p z) := ⟨rfl⟩

scoped instance ramifiedTopologicalRing : IsTopologicalRing (Ramified p z) :=
  IsModuleTopology.isTopologicalRing B _

scoped instance ramifiedUniformAddGroup : IsUniformAddGroup (Ramified p z) := by
  let _ := moduleTopology B (Ramified p z)
  let _ := IsModuleTopology.isTopologicalAddGroup B (Ramified p z)
  exact isUniformAddGroup_of_addCommGroup

scoped instance ramifiedTate [IsTateRing B] : IsTateRing (Ramified p z) :=
  IsTateRing.of_isModuleTopology (A := B)

omit [IsTopologicalRing B] in
theorem continuous_ramified : Continuous (algebraMap B (Ramified p z)) :=
  continuous_algebraMap B _

variable [IsUniformAddGroup B] [T2Space B] [CompleteSpace B]

theorem ramified_complete_t2 : CompleteSpace (Ramified p z) ∧ T2Space (Ramified p z) :=
  (isNaturallyComplete_iff (A := B) (M := Ramified p z)).mp
    IsNaturallyComplete.of_projective

scoped instance ramifiedComplete : CompleteSpace (Ramified p z) :=
  (ramified_complete_t2 p z).1

scoped instance ramifiedT2 : T2Space (Ramified p z) :=
  (ramified_complete_t2 p z).2

end
end ScottishTwentyOne
