module
public import LocalPerfectoid.Questions.Q20.SmallDegree
public import LocalPerfectoid.Questions.Q20.RadicalFamily
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-! # The four-generator theorem at every prime, including torsion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent

variable {A B D : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing D] [Algebra A D]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

omit [Algebra.IsIntegral A B] in
theorem Image.from_quartic_any (hs : SwanSeminormal B) (b : B)
    {F : A[X]} (hF : F.Monic) (hd : F.natDegree ≤ 4)
    (hb : aeval b F = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    Image.FromCompletion w hw p b := by
  classical
  let G := Equiv.Perm (Fin F.natDegree)
  have hG := Equiv.Perm.isSolvable (α := Fin F.natDegree) (by rwa [Nat.card_fin])
  obtain ⟨R, _, _, _, act, sm, inv, x, hi, _, hx, _⟩ :=
    Ordered.symmetric (Laurent.perfectoid_swan (p := p)) (perfect_residue p) hF
  have := Algebra.IsInvariant.isIntegral A R G
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, hj, ⟨ρ⟩⟩ := Solvable.target_any (p := p) G hi
  have ht := Ordered.map_factor ρ.toRingHom hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A R) = algebraMap A P from
    RingHom.ext ρ.commutes] at ht
  exact Image.from_equation w hw hs hF b hb G hj (fun i ↦ ρ (x i)) ht

namespace SwanObject
variable (A D) [Module.Finite A D]
local notation "d" => Submodule.spanFinrank (⊤ : Submodule A D)

/-- Cayley–Hamilton for finite modules avoids any assumption of flatness. -/
theorem four_generators_any (hd : d ≤ 4)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    let S := ring D
    let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
    let : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
    PerfectoidCompletion S w p hw := by
  intro S alg tower intS
  apply perfectoid_family_any (B := ↥S) (swan D) (IsScalarTower.toAlgHom A D S)
    (subintegral D) Set.univ (by simp) _ w hw
  intro x _
  obtain ⟨F, hF, hdeg, he⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero A (Algebra.lmul A D x)
  refine Or.inl ⟨F, hF, hdeg.le.trans hd, ?_⟩
  rw [aeval_algHom_apply] at he
  exact Algebra.lmul_injective (R := A) <| by simpa using he

end SwanObject
end ScottishTwenty
end
