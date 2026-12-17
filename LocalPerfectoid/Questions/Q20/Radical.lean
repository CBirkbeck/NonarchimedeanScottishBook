module
public import LocalPerfectoid.Questions.Q20.RadicalDescent
public import LocalPerfectoid.Questions.Q20.CycloPlus
public import LocalPerfectoid.Questions.Q20.CompletionCriterion

/-! # The radical case with no roots of unity assumed -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Cyclo

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
local notation "E" => Ext p A
local notation "D" => Ext p B

/-- Every integral Swan quotient of a single radical equation of degree p
has perfectoid uniform completion. The radicand may be any element of A. -/
theorem perfectoid_radical (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (b : B) (h : Surjective (aeval (R := A) b))
    {a : A} (hb : b ^ p = algebraMap A B a)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  cases subsingleton_or_nontrivial B with
  | inl hB =>
    apply (completion_iff_mod_p w hw hu).mpr
    exact fun _ ↦ ⟨0, 0, Subtype.ext (Subsingleton.elim _ _)⟩
  | inr hB =>
    have : Nontrivial A := (algebraMap A B).domain_nontrivial
    have := Cyclo.finite p A
    have : Module.Free A (E) :=
      Module.Free.of_basis (AdjoinRoot.powerBasis' (cyclotomic.monic p A)).basis
    let _ := moduleTopology A (E)
    let _ := IsModuleTopology.isTopologicalAddGroup A (E)
    let _ := IsTopologicalAddGroup.rightUniformSpace (E)
    have : IsUniformAddGroup (E) := isUniformAddGroup_of_addCommGroup
    have : IsModuleTopology A (E) := ⟨rfl⟩
    have : IsTopologicalRing (E) := IsModuleTopology.isTopologicalRing A _
    have : IsTateRing (E) := IsTateRing.of_isModuleTopology (A := A)
    obtain ⟨hc, ht⟩ := (isNaturallyComplete_iff (A := A) (M := E)).mp
      IsNaturallyComplete.of_projective
    have := tate p hu
    let := baseAlgebra (A := A) (B := B) p
    let := baseTower (A := A) (B := B) p
    exact via_radical hu (plus_eq p hu (D)) hs b h hb w hw

end ScottishTwenty
end
