module
public import LocalPerfectoid.Questions.Q20.IntegralTorsion
public import LocalPerfectoid.Questions.Q20.IntegralGlue
public import LocalPerfectoid.Questions.Q20.IntegralRadical
public import LocalPerfectoid.Questions.Q20.SwanObject

/-! # Problem 20 for integral perfectoid rings, with arbitrary p-torsion -/

@[expose] public section
noncomputable section
open TauCeti.Perfectoid ScottishTwenty

namespace LocalPerfectoid.ScottishBook
variable (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

include R in
/-- The ordinary p-adic completion of any integral Swan-seminormal algebra
over an integral perfectoid ring is integral perfectoid. -/
theorem problem20_integral (hs : SwanSeminormal S) :
    IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : S)}) S) := by
  have := reduced_of_swan hs
  have h := IntegralSwan.torsion_free_completion p R hs
  apply IntegralGlue.perfectoid p S h _ (IntegralGlue.lift_radical p R _ h)
  intro x
  obtain ⟨y, hy⟩ := IntegralSwan.roots p R hs x
  exact ⟨y, Ideal.le_radical (Ideal.mem_span_singleton.mpr hy)⟩

include R in
/-- The actual Swan seminormalization, including when the initial algebra
has nilpotents or the seminormalization fails to be finite. -/
theorem problem20_integral_swan :
    IsIntegralPerfectoid p
      (AdicCompletion (Ideal.span {(p : SwanObject.ring S)}) (SwanObject.ring S)) := by
  let := ((algebraMap S (SwanObject.ring S)).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S (SwanObject.ring S) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral S (SwanObject.ring S) := ⟨(SwanObject.subintegral S).integral⟩
  have : Algebra.IsIntegral R (SwanObject.ring S) := Algebra.IsIntegral.trans S
  exact problem20_integral p R _ (SwanObject.swan S)

end LocalPerfectoid.ScottishBook
end
