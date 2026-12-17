module

public import LocalPerfectoid.Questions.Q27.Single

/-! # The idempotents give a strictly ascending chain of ideals -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)]

/-- The ideals supported in the first n coordinates cannot stabilize. -/
theorem not_noetherian : ¬ IsNoetherianRing (Seq K E) := by
  intro h
  let I : ℕ →o Ideal (Seq K E) := {
    toFun n := ⨅ i ≥ n, RingHom.ker (eval K E i)
    monotone' := fun _ _ hnm ↦ le_iInf fun i ↦ le_iInf fun hi ↦
      iInf₂_le i (hnm.trans hi) }
  have hm (n : ℕ) (a : Seq K E) : a ∈ I n ↔ ∀ i ≥ n, eval K E i a = 0 := by
    simp [I,Submodule.mem_iInf,RingHom.mem_ker]
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr h I
  have h1 : single K E n 1 ∈ I n := by
    rw [hn (n+1) (by omega),hm]
    exact fun i hi ↦ eval_single_ne K E i n (by omega) _
  have h0 := (hm n _).mp h1 n le_rfl
  rw [eval_single] at h0
  have hu : ‖(1:E n)‖ = 1 := norm_one
  rw [h0,norm_zero] at hu
  exact zero_ne_one hu

end ScottishTwentySeven
