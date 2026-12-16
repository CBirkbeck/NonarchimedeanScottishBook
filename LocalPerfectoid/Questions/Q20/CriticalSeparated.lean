module
public import LocalPerfectoid.Questions.Q20.CriticalLattice
public import LocalPerfectoid.Questions.Q20.CriticalOrderOf
public import LocalPerfectoid.Questions.Q20.BaseDescent

/-! # Perfectoid completion for separated tame critical points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000

variable (p : ℕ) [hp : Fact p.Prime] {A I : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [Fintype I]
local notation "S" => powerBoundedSubring A
variable {F : Polynomial (powerBoundedSubring A)} {a : I → ↥(powerBoundedSubring A)} {n : I → ℕ} {c : ↥(powerBoundedSubring A)}

local notation "P" => F.map (algebraMap (S) A)

/-- A critical factorization over the lattice suffices. The negative critical
values may be arbitrary elements, including zero divisors. -/
theorem separated (hF : F.Monic) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hc : IsUnit c) (hd : F.derivative = C c * ∏ i, (X-C (a i))^n i)
    (ho : ∀ i, (X-C (a i))^(n i+1) ∣ F-C (F.eval (a i)))
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (P)) := (hF.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (P)) := by
  obtain ⟨G,_,_,R,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_,t,ht⟩ :=
    cover p (A := A) (fun i ↦ n i + 1) (fun _ ↦ Nat.succ_pos _) (fun i ↦ -F.eval (a i))
  obtain ⟨v,hv⟩ := exists_parameter R
  apply SwanObject.base_descent p G he w hw v hv (P) (hF.map _)
  exact after_base p hF ha hc hd ho he.continuous t ht v hv

/-- In particular the derivative factorization alone suffices if no integer
up to a critical multiplicity is a zero divisor. -/
theorem separated_of_regular (hF : F.Monic)
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hc : IsUnit c) (hd : F.derivative = C c * ∏ i, (X-C (a i))^n i)
    (hr : ∀ i (k : ℕ), 0 < k → k ≤ n i → IsRegular (k:S))
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (P)) := (hF.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (P)) :=
  separated p hF ha hc hd (orders hd hr) w hw

/-- Simple separated critical points place no further condition on the base. -/
theorem simple (hF : F.Monic) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hc : IsUnit c) (hd : F.derivative = C c * ∏ i, (X-C (a i)))
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (P)) := (hF.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (P)) :=
  separated_of_regular p hF ha hc (n := fun _ ↦ 1) (by simpa only [pow_one] using hd)
    (fun _ k hk hk' ↦ by rw [show k = 1 by omega,Nat.cast_one];exact isRegular_one) w hw

end ScottishTwenty.Critical
end
