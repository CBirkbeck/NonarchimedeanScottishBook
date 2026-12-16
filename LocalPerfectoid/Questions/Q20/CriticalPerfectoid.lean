module
public import LocalPerfectoid.Questions.Q20.CriticalDescent
public import LocalPerfectoid.Questions.Q20.SwanCriterion
public import LocalPerfectoid.Questions.Q20.FiniteQuestion

/-! # Uniform completions in the presence of separated tame critical points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical.Data
open Polynomial Function TauCeti TauCeti.Huber TauCeti.Perfectoid
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
variable {A B ι : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Fintype ι] (D : Data (powerBoundedSubring A) ι)
local notation "S" => powerBoundedSubring A
local notation "F" => D.F.map (algebraMap (powerBoundedSubring A) A)

theorem perfectoid {e : AdjoinRoot (F) →ₐ[A] B} (he : Subintegral e.toRingHom)
    (hs : SwanSeminormal B) (w : S) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  have : IsIntegralPerfectoid p (S) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  obtain ⟨v,hv,hd,ha⟩ := adjustment (p := p) (A := A)
  apply completion_of_surjective B w hw v hv
    ((pow_dvd_pow v (Nat.le_mul_of_pos_right p hp.out.pos)).trans hd)
  intro b
  cases subsingleton_or_nontrivial (S) with
  | inl h =>
    have h0 : (0:plus A B) = 1 := by
      simpa using congrArg (algebraMap (S) (plus A B)) (Subsingleton.elim 0 1)
    exact ⟨0,by rw [(subsingleton_of_zero_eq_one h0).elim (b - 0^p) 0];exact dvd_zero _⟩
  | inr h =>
    obtain ⟨y,z,hy,hz,he'⟩ := D.integral_root he (Laurent.perfectoid_swan (p := p)) hs
      (Descent.integral_perfect_residue p A) hd ha hv.isUnit b.val b.property
    rw [parameter,←map_pow]
    exact ⟨⟨y,hy⟩,⟨z,hz⟩,Subtype.ext he'⟩

theorem statement (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (F)) := (D.monic.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (F)) := by
  intro fin
  unfold SwanObject.Statement
  intro T alg tower intT
  exact D.perfectoid (e := IsScalarTower.toAlgHom A (AdjoinRoot (F)) T)
    (SwanObject.subintegral _) (SwanObject.swan _) w hw

end ScottishTwenty.Critical.Data
end
