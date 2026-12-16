module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.ActionAny
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.TargetAny

/-! # Perfectoid completion as a finite group splitting problem -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

open Solvable Ordered Descent

variable {B D : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

omit [Algebra.IsIntegral A B] in
include hi in
theorem target_iff (j : B →ₐ[A] D) (hj : Subintegral j.toRingHom) (hs : SwanSeminormal D) :
    PerfectoidCompletion D w p hw ↔ HasTarget p G A B := by
  obtain ⟨hi',act,hc,hInv,_⟩ := lift_action (Laurent.perfectoid_swan (p := p))
    (perfect_residue p) hs (j := j) hj hi (fun s : G ↦ MulSemiringAction.toAlgHom A B s)
    (fun x ↦ one_smul G x) (fun s t x ↦ mul_smul s t x)
    (fun _ _ f g h ↦ Vertical.conjugate G f g h)
  constructor
  · intro h
    obtain ⟨P,_,_,_,_,_,_,_,_,_,_,_,_,_,he,⟨ρ⟩⟩ := cover_any G hi' hw h
    exact ⟨P,inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, he,⟨ρ.comp j⟩⟩
  rintro ⟨P,_,_,_,_,_,_,_,_,_,_,_,_,_,he,⟨φ⟩⟩
  obtain ⟨ρ,_⟩ := Subintegral.algebra_lift (e := j) hj (Laurent.perfectoid_swan (p := p)) φ
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  apply perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨F,hF⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A D G b.val)
  have hb : aeval b.val F = 0 := by
    rw [aeval_def,←eval_map,hF]
    exact MulSemiringAction.eval_charpoly G _
  apply scaled_of_splitting G he v b hs (fun g : G ↦ ρ (g • b.val)) F hb
  have h' := congrArg (Polynomial.map ρ.toRingHom) hF
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A D) = algebraMap A P from
    RingHom.ext ρ.commutes, MulSemiringAction.charpoly_eq] at h'
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h'

include hi in
/-- An algebra map into the perfectoid target is enough. It need
not be injective or equivariant, even for wild group actions. -/
theorem statement_iff_target :
    Statement p w hw B ↔ HasTarget p G A B := by
  let D := ring B
  let : Algebra A D := ((algebraMap B D).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans B
  exact target_iff p G hi w hw (IsScalarTower.toAlgHom A B D) (subintegral B) (swan B)

end ScottishTwenty.Shell
end
