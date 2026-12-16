module
public import LocalPerfectoid.Questions.Q20.SwanUnramified

/-! # Unramifiedness, seminormality and the module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (B : Type) [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [T2Space B]

omit [Fact p.Prime] in
theorem complete_criterion [CompleteSpace B] :
    IsPerfectoidTateRing p B ↔ IsPerfectoidTateRing p (Completion B) := by
  let i := (Completion.coeRingHom : B →+* Completion B)
  have h := Completion.isUniformInducing_coe B
  have hs : Surjective i := by
    intro y
    have hy := (Completion.denseRange_coe (α:=B)) y
    rwa [h.isComplete_range.isClosed.closure_eq] at hy
  have hi : Injective i := Completion.coe_injective B
  let e := RingEquiv.ofBijective i ⟨hi,hs⟩
  have hc : Continuous e := Completion.continuous_coe B
  have hc' : Continuous e.symm := by
    apply h.isInducing.continuous_iff.mpr
    change Continuous ((e : B → Completion B) ∘ e.symm)
    rw [show (e : B → Completion B) ∘ e.symm = id from funext e.apply_symm_apply]
    exact continuous_id
  exact ⟨fun _ ↦ IsPerfectoidTateRing.of_ringEquiv e hc hc',
    fun _ ↦ IsPerfectoidTateRing.of_ringEquiv e.symm hc' hc⟩

variable [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]

include p in
/-- A ring-theoretic characterization for all finite Hausdorff algebras. -/
theorem swan_iff_reduced_unramified :
    SwanSeminormal B ↔ IsReduced B ∧ Algebra.FormallyUnramified A B := by
  let := module_complete (A := A) (B := B)
  have h : IsPerfectoidTateRing p B ↔ SwanSeminormal B := perfectoid_iff p (A:=A) (B:=B)
  rw [←h,complete_criterion,completion_iff p A B]
  simp only [closure_singleton,Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨⟨h.2⟩,h.1⟩,fun h ↦ ⟨h.2,h.1.eq_zero⟩⟩

include p in
/-- Every finite Hausdorff Swan algebra is unramified, including
at the algebraic primes which do not define analytic points. -/
theorem unramified_of_swan (hs : SwanSeminormal B) : Algebra.FormallyUnramified A B :=
  ((swan_iff_reduced_unramified p A B).mp hs).2

end ScottishTwenty.Ordinary
end
