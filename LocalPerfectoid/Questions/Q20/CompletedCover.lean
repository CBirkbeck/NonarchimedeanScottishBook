module
public import LocalPerfectoid.Questions.Q20.IntegralTower

/-! # Uniform completion of an integral algebra with finite group action -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open scoped nonZeroDivisors
variable {A B G : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] {w : powerBoundedSubring A}

/-- Pin the scalar structures to the chosen algebra and action, avoiding the default
pointwise scalar structures when the target is a completion. -/
abbrev ActionComm (G A B : Type) [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] := SMulCommClass G A B

abbrev ActionCont (G B : Type) [Group G] [CommRing B] [TopologicalSpace B]
    [MulSemiringAction G B] := ContinuousConstSMul G B

theorem continuous_action (G B : Type) [Group G] [CommRing B] [TopologicalSpace B]
    [MulSemiringAction G B] (h : ∀ g, Continuous (MulSemiringAction.toRingHom G B g)) :
    ActionCont G B := ⟨h⟩

section Topology
variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    (hw : IsPseudoUniformizer (w : A))
    (hb : (𝓝 (0 : B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsUniformAddGroup B] in
include hb in
theorem uniform [IsLocalization.Away (parameter B w) B] : IsUniform B := by
  have hi : Injective (algebraMap (plus A B) B) := Subtype.val_injective
  have hu := (isPseudoUniformizer_algebraMap_of_hasBasis hb).isUnit
  have hr := mem_nonZeroDivisors_of_injective hi hu.mem_nonZeroDivisors
  apply isUniform_of_dvd_of_pow_dvd_pow hb (by decide : 1 < 2) hr
  exact fun _ ↦ (IsIntegrallyClosedIn.pow_dvd_pow_iff (by decide : 2 ≠ 0) hu).mp

include hb hw in
theorem completed [IsUniform A] (hi : Injective (algebraMap A B))
    (hu : IsUnit (Fintype.card G : A)) :
    ∃ (_ : Algebra A (Completion B)) (_ : MulSemiringAction G (Completion B))
      (_ : ActionCont G (Completion B)) (_ : ActionComm G A (Completion B))
      (_ : Algebra.IsInvariant A (Completion B) G),
      IsEmbedding (algebraMap A (Completion B)) ∧
      (∀ a, algebraMap A (Completion B) a = ↑(algebraMap A B a)) ∧
      (∀ (g : G) (x : B), MulSemiringAction.toRingHom G (Completion B) g (x : Completion B) =
        ↑(g • x)) := by
  let i : B →+* Completion B := Completion.coeRingHom
  let f := i.comp (algebraMap A B)
  let _ := f.toAlgebra
  have hclosed : IsClosedEmbedding (algebraMap A (Completion B)) := Envelope.closed hw hb hi
  have : ContinuousConstSMul G B :=
    ⟨fun g ↦ Envelope.cont hb (MulSemiringAction.toAlgHom A B g)⟩
  obtain ⟨act, hc, he⟩ := complete_action G B
  have hcomm : ActionComm G A (Completion B) :=
    comm_of_fix (G := G) (A := A) (B := Completion B) (fun g a ↦
      (he g (algebraMap A B a)).trans (congrArg i (smul_algebraMap g a)))
  have hInv : Algebra.IsInvariant A (Completion B) G :=
    invariant_of_closed i Completion.denseRange_coe hc he hu hclosed.isClosed_range (by
      intro b hb
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) b hb
      exact ⟨a, congrArg i ha⟩)
  exact ⟨f.toAlgebra, act, continuous_action G _ hc, hcomm, hInv, hclosed.isEmbedding, fun _ ↦ rfl,
    he⟩

end Topology

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] [Algebra.IsIntegral A B]

theorem cover_order (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (Nat.card G : A)) (hi : Injective (algebraMap A B))
    (hw : IsPseudoUniformizer (w : A)) (hP : PerfectoidCompletion B w p hw) :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧ Nonempty (B →ₐ[A] P) := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have ht : IsPerfectoidTateRing p (Completion B) := hP.2
  obtain ⟨a, act, hc, hcomm, hInv, he, hej, _⟩ := completed (G := G) hw hb hi
    (by rwa [← Nat.card_eq_fintype_card])
  let j : B →ₐ[A] Completion B :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  exact ⟨Completion B, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ht, a, act, hc, hcomm, hInv, he, ⟨j⟩⟩

omit [Fintype G] in
theorem unit_subgroup {R : Type} [CommRing R] (H : Subgroup G) (hu : IsUnit (Nat.card G : R)) :
    IsUnit (Nat.card H : R) := by
  rw [← H.index_mul_card, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

omit [Fintype G] in
theorem unit_quotient {R : Type} [CommRing R] (H : Subgroup G)
    (hu : IsUnit (Nat.card G : R)) : IsUnit (Nat.card (G ⧸ H) : R) := by
  rw [← H.index_mul_card, Nat.cast_mul] at hu
  rw [← H.index_eq_card]
  exact isUnit_of_mul_isUnit_left hu

theorem cover (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B))
    (hw : IsPseudoUniformizer (w : A)) (hP : PerfectoidCompletion B w p hw) :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧ Nonempty (B →ₐ[A] P) :=
  cover_order G (unit_nat hu Nat.card_pos) hi hw hP

end ScottishTwenty.Solvable
end
