module

public import LocalPerfectoid.Questions.Q05.FiveTate
public import TauCeti.RingTheory.AdicCompletion.UniformCompletion

@[expose] public section

namespace ScottishFive.TateModel
open scoped nonZeroDivisors
open TauCeti.Huber UniformSpace Topology
noncomputable section

variable (p : ℕ) (H : Type*) [CommRing H]

/-- Completion of H in its own p-adic topology identifies with the closure
of H inside the completed Tate localisation. -/
theorem exists_baseEquiv (hp : (p : H) ∈ nonZeroDivisors H) :
    ∃ e : AdicCompletion (Ideal.span {(p : H)}) H ≃+*
        (pair p H).completion.ringOfDefinition,
      ∀ a : H, (e (algebraMap H _ a)).val =
        (↑(algebraMap H (TateModel p H) a) : Completion (TateModel p H)) := by
  let I := Ideal.span {(p : H)}
  let : WithIdeal H := ⟨I⟩
  have hI : IsAdic I := rfl
  let A := TateModel p H
  let f := algebraMap H A
  have hf : IsUniformInducing f := by
    refine AddMonoidHom.isUniformInducing_of_isInducing
      (IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_)
    refine hI.hasBasis_nhds_zero.eq_of_same_basis
      (((basis p H).comap f).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_)
    ext a
    simp only [I, Ideal.span_singleton_pow, SetLike.mem_coe, Set.mem_preimage,
      Ideal.mem_span_singleton, f]
    exact algebraMap_mem_awayNhd_iff hp
  let g : H →+* Completion A := Completion.coeRingHom.comp f
  have hg : IsUniformInducing g := (Completion.isUniformInducing_coe _).comp hf
  let G := Completion.extensionHom g hg.isInducing.continuous
  have hG : IsUniformInducing G := Completion.isUniformInducing_extension hg
  have Gcoe (x : H) : G x = (f x : Completion A) := Completion.extensionHom_coe _ _ _
  let B := (f.range.map (Completion.coeRingHom : A →+* Completion A))
  have heq : G.range = B.topologicalClosure := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using Completion.induction_on with
      | hp => exact B.isClosed_topologicalClosure.preimage hG.isInducing.continuous
      | ih a =>
        rw [Gcoe]
        exact B.le_topologicalClosure ⟨f a, ⟨a, rfl⟩, rfl⟩
    · refine B.topologicalClosure_minimal ?_ hG.isComplete_range.isClosed
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Gcoe x⟩
  let e := RingEquiv.ofBijective G.rangeRestrict
    ⟨fun x y he ↦ hG.injective (congrArg Subtype.val he), G.rangeRestrict_surjective⟩
  let d := hI.completionEquivAdicCompletion (Submodule.fg_span_singleton _)
  have eq : G.range = (pair p H).completion.ringOfDefinition := by
    rw [PairOfDefinition.completion_ringOfDefinition]
    rw [heq]
    ext x
    rw [PairOfDefinition.mem_completionRingOfDefinition_iff, pair_ring]
    rfl
  refine ⟨d.symm.trans (e.trans (RingEquiv.subringCongr eq)), fun a ↦ ?_⟩
  change G (d.symm (algebraMap H (AdicCompletion I H) a)) = _
  rw [show d.symm (algebraMap H (AdicCompletion I H) a) = a from
    hI.completionEquivAdicCompletion_symm_algebraMap _ a]
  exact Gcoe a

theorem exists_integralEquiv (hp : (p : H) ∈ nonZeroDivisors H)
    (hsat : ∀ a : H, ∀ n : ℕ, 0 < n → (p : H) ∣ a^n → (p : H) ∣ a) :
    ∃ e : AdicCompletion (Ideal.span {(p : H)}) H ≃+*
        powerBoundedSubring (Completion (TateModel p H)),
      ∀ a : H, (e (algebraMap H _ a)).val =
        (↑(algebraMap H (TateModel p H) a) : Completion (TateModel p H)) := by
  obtain ⟨d, hd⟩ := exists_baseEquiv p H hp
  have eq : (pair p H).completion.ringOfDefinition =
      powerBoundedSubring (Completion (TateModel p H)) := by
    rw [PairOfDefinition.completion_ringOfDefinition]
    rw [complete_power_bounded_eq p H hp hsat]
    ext x
    rw [PairOfDefinition.mem_completionRingOfDefinition_iff, pair_ring]
    rfl
  exact ⟨d.trans (RingEquiv.subringCongr eq), hd⟩

def integralEquiv (hp : (p : H) ∈ nonZeroDivisors H)
    (hsat : ∀ a : H, ∀ n : ℕ, 0 < n → (p : H) ∣ a^n → (p : H) ∣ a) :
    AdicCompletion (Ideal.span {(p : H)}) H ≃+*
      powerBoundedSubring (Completion (TateModel p H)) :=
  (exists_integralEquiv p H hp hsat).choose

@[simp] theorem integralEquiv_algebraMap (hp : (p : H) ∈ nonZeroDivisors H)
    (hsat : ∀ a : H, ∀ n : ℕ, 0 < n → (p : H) ∣ a^n → (p : H) ∣ a) (a : H) :
    (integralEquiv p H hp hsat (algebraMap H _ a)).val =
      (↑(algebraMap H (TateModel p H) a) : Completion (TateModel p H)) :=
  (exists_integralEquiv p H hp hsat).choose_spec a

end
end ScottishFive.TateModel
