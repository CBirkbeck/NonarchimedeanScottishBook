module
public import LocalPerfectoid.Questions.Q20.SlowDouble
public import LocalPerfectoid.Questions.Q20.DoubleModule
public import LocalPerfectoid.Questions.Q20.DoubleRadical
public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.SwanLimit

/-! # Ordinary completion can fail to be a Huber ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace

/-- Failure of the ordinary completion for an algebra with its module topology. -/
abbrev ModuleObstruction (A S : Type) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing S] [Algebra A S] : Prop :=
  let := moduleTopology A S
  let := IsModuleTopology.isTopologicalAddGroup A S
  let := IsTopologicalAddGroup.rightUniformSpace S
  let : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  ∃ _ : IsTopologicalRing S, T2Space S ∧ ¬Module.Finite A S ∧ ¬FirstCountableTopology S ∧
    ¬FirstCountableTopology (Completion S) ∧ ¬IsHuberRing (Completion S)

/-- Here the topology is the module topology on the actual Swan
seminormalization, with its additive uniformity. -/
def ModuleFailure (A C : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing C]
    [Algebra A C] :
    Prop :=
  let S := ↥(SwanObject.ring C)
  let : Algebra A S := ((algebraMap C S).comp (algebraMap A C)).toAlgebra
  ModuleObstruction A S

namespace Double
variable {A : Type} [NormedCommRing A] [IsTateRing A]

omit [IsTateRing A] in
private theorem transfer {S : Type} [CommRing S] [Algebra A S] [TopologicalSpace S]
    [IsModuleTopology A S] (J : Ideal A) (e : S ≃ₐ[A] ring A J) :
    IsTopologicalRing S ∧ T2Space S := by
  have := IsModuleTopology.isTopologicalAddGroup A S
  let g := (ring A J).val.comp e.toAlgHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  refine ⟨?_, T2Space.of_injective_continuous hg
    (IsModuleTopology.continuous_of_linearMap g.toLinearMap)⟩
  let := moduleTopology A (ring A J)
  have : IsModuleTopology A (ring A J) := ⟨rfl⟩
  have := module_ring J
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hv : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  refine { continuous_mul := ?_ }
  have h : Continuous (fun z : S × S ↦ e.symm (e z.1 * e z.2)) :=
    hv.comp ((he.comp continuous_fst).mul (he.comp continuous_snd))
  simpa only [← map_mul, e.symm_apply_apply] using h

private theorem huber_countable (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsHuberRing R] : FirstCountableTopology R := inferInstance

private theorem failure_of_equiv {K : Type} [NormedField K]
    (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
    (sep : ∀ a b : A, (∀ n, ρ n a = ρ n b) → a = b)
    (full : ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
      ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C)
    {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1) {d : A} (hd : ∀ i, ρ i d = π ^ i)
    {S : Type} [CommRing S] [Algebra A S]
    (e : S ≃ₐ[A] ring A (Ideal.span {d}).radical) : ModuleObstruction A S := by
  let J := Ideal.span {d}
  let := moduleTopology A S
  have : IsModuleTopology A S := ⟨rfl⟩
  obtain ⟨tr, t₂⟩ := transfer (S := S) J.radical e
  have hn := not_first_countable (S := S) ρ hρ sep full hπ hr hd e
  let := IsModuleTopology.isTopologicalAddGroup A S
  let := IsTopologicalAddGroup.rightUniformSpace S
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  have hc : ¬FirstCountableTopology (Completion S) :=
    fun _ ↦ hn (Completion.isUniformInducing_coe S).isInducing.firstCountableTopology
  refine ⟨tr, t₂, fun h ↦ ?_, hn, hc, fun h ↦ hc (huber_countable (Completion S))⟩
  have : IsTateRing S := IsTateRing.of_isModuleTopology (A := A)
  exact hn (huber_countable S)

theorem failure {K : Type} [NormedField K] (hs : SwanSeminormal A)
    (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
    (sep : ∀ a b : A, (∀ n, ρ n a = ρ n b) → a = b)
    (full : ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
      ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C)
    {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1) {d : A} (hd : ∀ i, ρ i d = π ^ i) :
    ModuleFailure A (ring A (Ideal.span {d})) := by
  let J := Ideal.span {d}
  let C := ↥(ring A J)
  let S := ↥(SwanObject.ring C)
  let : Algebra A S := ((algebraMap C S).comp (algebraMap A C)).toAlgebra
  obtain ⟨e, _⟩ := swanObject_equiv A J hs
  exact failure_of_equiv (S := S) ρ hρ sep full hπ hr hd e

end Double
end ScottishTwenty.Ordinary
end
