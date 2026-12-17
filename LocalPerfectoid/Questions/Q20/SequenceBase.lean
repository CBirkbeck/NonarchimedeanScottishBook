module
public import LocalPerfectoid.Questions.Q20.BoundaryProduct

/-! # The perfectoid ring of bounded sequences over a perfectoid field -/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid ScottishTwenty.Shell

set_option maxHeartbeats 1000000

theorem sequence_base (p : ℕ) [Fact p.Prime] (K : Type)
    [NormedField K] [IsUltrametricDist K] [IsTateRing K] [CompleteSpace K]
    [IsPerfectoidTateRing p K] :
    ∃ (π : K), π ≠ 0 ∧ ‖π‖ < 1 ∧
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (_ : IsTateRing A) (_ : IsPerfectoidTateRing p A) (ρ : ℕ → A →+* K),
    (∀ n a, ‖ρ n a‖ ≤ ‖a‖) ∧
    (∀ a b, (∀ n, ρ n a = ρ n b) → a = b) ∧
    ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) → ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C := by
  obtain ⟨π, hπ, hd, hs, -⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := K)
  obtain ⟨h0,h1⟩ := isPseudoUniformizer_iff_norm_lt_one.mp hπ
  let E := fun _ : ℕ ↦ K
  have h : ∀ i, ‖(1 : E i)‖ ≤ 1 := fun _ ↦ norm_one.le
  let w : Scale K ‖(π:K)‖ := {
    u := Units.mk0 _ h0
    small := le_rfl
    large := (norm_inv _).le
  }
  have : IsTateRing (Box E h) := (Box.scale h (fun _ ↦ w)).tate h1
  have bound (z : powerBoundedSubring K) (hz : π ^ p ∣ z) : ‖(z : K)‖ ≤ ‖(π : K)‖ ^ p := by
    obtain ⟨b,rfl⟩ := hz
    change ‖(π:K)^p * (b:K)‖ ≤ _
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity)
      (isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp b.property))
  have : IsPerfectoidTateRing p (Box E h) := by
    apply Box.perfectoid h (fun _ ↦ w) (norm_pos_iff.mpr h0) h1 (fun _ x {_} _ ↦ norm_pow x _)
    · intro i
      simpa using bound _ hd
    · intro i x hx
      let a : powerBoundedSubring K :=
        ⟨x,mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hx)⟩
      obtain ⟨y,hy⟩ := hs a
      refine ⟨y,?_⟩
      rw [norm_sub_rev]
      exact bound _ hy
  refine ⟨π,h0,h1,Box E h, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Box.eval, fun n a ↦ Box.eval_le a n, fun _ _ ↦ Box.ext, ?_⟩
  exact fun x C hx ↦ ⟨Box.ofFn h x hx,fun _ ↦ rfl,Box.norm_le hx⟩

end ScottishTwenty.Ordinary
end
