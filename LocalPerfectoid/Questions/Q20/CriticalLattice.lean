module
public import LocalPerfectoid.Questions.Q20.CriticalTame
public import LocalPerfectoid.Questions.Q20.CriticalCover

/-! # The critical-point criterion after a faithful invariant base extension -/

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

private lemma transport (D : Data (S) I) {H : A[X]} (hH : H.Monic)
    (h : H = D.F.map (algebraMap (S) A)) (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot H) := hH.finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot H) := by
  subst H
  exact D.statement w hw

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] [Algebra A R]
local notation "T" => powerBoundedSubring R


omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
theorem after_base (hF : F.Monic) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hc : IsUnit c) (hd : F.derivative = C c * ∏ i, (X-C (a i))^n i)
    (ho : ∀ i, (X-C (a i))^(n i+1) ∣ F-C (F.eval (a i)))
    (he : Continuous (algebraMap A R)) (t : I → ↥(powerBoundedSubring R))
    (ht : ∀ i, (t i).val ^ (n i + 1) = algebraMap A R (- (F.eval (a i)).val))
    (v : T) (hv : IsPseudoUniformizer (v:R)) :
    let _ : Module.Finite R (AdjoinRoot ((F.map (algebraMap (S) A)).map (algebraMap A R))) :=
      ((hF.map (algebraMap (S) A)).map (algebraMap A R)).finite_adjoinRoot
    SwanObject.Statement p v hv (AdjoinRoot ((F.map (algebraMap (S) A)).map (algebraMap A R))) := by
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let φ := ((algebraMap A R).comp (S).subtype).codRestrict (T) fun b ↦
    mem_powerBoundedSubring.mpr <| IsPowerBounded.map_of_isPseudoUniformizer
      hw he.continuousAt (mem_powerBoundedSubring.mp b.property)
  obtain ⟨D,hD⟩ := prepare hF ha hc hd ho φ t (fun i ↦ Subtype.ext (ht i))
  refine transport p D ((hF.map (algebraMap (S) A)).map (algebraMap A R)) ?_ v hv
  rw [hD,Polynomial.map_map,Polynomial.map_map]
  rfl

end ScottishTwenty.Critical
end
