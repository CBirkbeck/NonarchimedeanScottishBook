module
public import LocalPerfectoid.Questions.Q20.SwanEquation
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # General monic equations of degree at most four -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent

variable {A B S : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing S] [Algebra A S]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] (hu : IsUnit (p:A))
    (hs : SwanSeminormal B) {F : A[X]} (hF : F.Monic) (hd : F.natDegree ≤ 4)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

include hu in
theorem four {n : ℕ} (hn : n ≤ 4) : groupCase p w hw (Equiv.Perm (Fin n)) := by
  have := Equiv.Perm.isSolvable (α := Fin n) (by rwa [Nat.card_fin])
  intro D _ _ _ _ _ _ hi hD
  exact Solvable.perfectoid (Equiv.Perm (Fin n)) hu hi hD w hw

include hp hF hd in
omit [Algebra.IsIntegral A B] in
theorem split_quartic (b : B) (hb : aeval b F = 0) : Solvable.Split (A := A) b := by
  let G := Equiv.Perm (Fin F.natDegree)
  have hG := Equiv.Perm.isSolvable (α := Fin F.natDegree) (by rwa [Nat.card_fin])
  obtain ⟨D,_,_,_,act,sm,inv,x,hi,_,hx,_⟩ :=
    symmetric (Laurent.perfectoid_swan (p := p)) (perfect_residue p) hF
  exact ⟨G,inferInstance,inferInstance,hG,D,inferInstance,inferInstance,
    act,sm,inv,_,x,F,hi,hb,hx⟩

include hu hs hF hd in
theorem quartic (b : B) (hg : Surjective (aeval (R := A) b)) (hb : aeval b F = 0) :
    PerfectoidCompletion B w p hw :=
  monogenic hF (four hu w hw hd) hs b hg hb

include hu hs hF hd in
theorem quartic_quotient {u : AdjoinRoot F →ₐ[A] S} (h : SwanMap u.toRingHom)
    (σ : S →ₐ[A] B) (hσ : Surjective σ) : PerfectoidCompletion B w p hw :=
  swan_quotient hF (four hu w hw hd) hs h σ hσ

include hu hF hd in
set_option maxHeartbeats 1200000 in
/-- No restriction on the discriminant, ramification, or the prime p. -/
theorem quartic_seminormalization :
    let R := AdjoinRoot F
    let S := SwanObject.ring R
    let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
    let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Module.Finite A R := hF.finite_adjoinRoot
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
    PerfectoidCompletion S w p hw := by
  intro R T alg tower fin inte
  exact quartic_quotient (B := ↥T) (S := ↥T) hu (SwanObject.swan R) hF hd w hw
    (u := IsScalarTower.toAlgHom A R T) (SwanObject.subintegral R).swanMap (AlgHom.id A T)
    (fun y ↦ ⟨y,rfl⟩)

end ScottishTwenty.Ordered
end
