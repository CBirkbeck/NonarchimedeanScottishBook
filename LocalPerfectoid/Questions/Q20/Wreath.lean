module
public import LocalPerfectoid.Questions.Q20.WreathOrbit

/-! # A solvable invariant overring of a two-step tower -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function


variable {A E D L : Type} [CommRing A] [CommRing E] [CommRing D] [CommRing L]
    [Algebra A E] [Algebra E D] [Algebra A D] [IsScalarTower A E D] [Algebra A L]
    (G H : Type) [Group G] [Group H] [MulSemiringAction G E] [SMulCommClass G A E]
    [MulSemiringAction H D] [SMulCommClass H E D]

local notation "W" => H ≀ᵣ G

variable [Fintype G] [Fintype H] [Algebra.IsInvariant A E G] [Algebra.IsInvariant E D H]

set_option maxHeartbeats 1200000 in
/-- Simultaneously realize every scalar twist in a faithful integral
extension. The algebra map from D is only required to respect A. -/
theorem wreath [IsReduced E] (hA : SwanSeminormal A)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (hk : Injective (algebraMap A E)) (hi : Injective (algebraMap E D)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : MulSemiringAction W R)
      (_ : SMulCommClass W A R) (_ : Algebra.IsInvariant A R W),
      Injective (algebraMap A R) ∧ Nonempty (D →ₐ[A] R) := by
  have : Algebra.IsIntegral E D := Algebra.IsInvariant.isIntegral E D H
  have : SMulCommClass H A D := by
    constructor
    intro h a d
    rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply A E D,
      MulSemiringAction.smul_mul,smul_algebraMap]
  obtain ⟨P,_,_,_,i,x,hj,hx⟩ := Wreath.simultaneous (A := A) G hi
  obtain ⟨hI,act,hc,inv⟩ := Wreath.invariant G H i x hx hj hk hA hf
  exact ⟨Wreath.algebra G H x,inferInstance,inferInstance,act,hc,inv,hI,⟨Wreath.copy G H x 1⟩⟩

end ScottishTwenty.Solvable
end
