module
public import LocalPerfectoid.Questions.Q20.SwanOrdinary
public import TauCeti.Topology.Algebra.IsUniformGroup.Quotient

/-! # When an ordinary Tate quotient has perfectoid separated completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] (f : A →+* B) (hf : IsOpenQuotientMap f)

omit [T2Space A] [IsTateRing B] in
include hf in
/-- An open quotient becomes surjective onto the separated completion.
Its new kernel is exactly the closure of the original kernel. -/
theorem completion_map :
    let g := (Completion.coeRingHom : B →+* Completion B).comp f
    Surjective g ∧ RingHom.ker g = (RingHom.ker f).closure := by
  let g := (Completion.coeRingHom : B →+* Completion B).comp f
  have hB : CompleteSpace B := IsOpenQuotientMap.completeSpace (f := f) hf
  constructor
  · intro y
    have hr := (Completion.isUniformInducing_coe B).isComplete_range.isClosed
    have hy := (Completion.denseRange_coe (α:=B)) y
    rw [hr.closure_eq] at hy
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨a,rfl⟩ := hf.surjective b
    exact ⟨a,rfl⟩
  · apply SetLike.ext'
    have eq : (RingHom.ker f : Set A) = f ⁻¹' {0} := rfl
    rw [Ideal.coe_closure,eq,←hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous,
      (Completion.isUniformInducing_coe B).isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton,closure_singleton]
    ext x
    change g x = 0 ↔ g x = (↑(0:B) : Completion B)
    rw [Completion.coe_zero]

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

include hf A in
theorem quotient_iff : IsPerfectoidTateRing p (Completion B) ↔
    (RingHom.ker f).closure.IsRadical := by
  let g := (Completion.coeRingHom : B →+* Completion B).comp f
  obtain ⟨hg,hk⟩ := completion_map f hf
  rw [←hk]
  change _ ↔ (RingHom.ker g).IsRadical
  constructor
  · intro hp
    have : IsReduced (Completion B) := IsPerfectoidTateRing.isReduced p
    apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
    intro x hx
    exact IsReduced.eq_zero (x:=g x) ⟨2,by rw [←map_pow]; exact hx⟩
  · intro hr
    let I := RingHom.ker g
    have hc : Continuous g := (Completion.continuous_coe B).comp hf.continuous
    have : IsClosed (I : Set A) := RingHom.isClosed_ker (f := g) hc
    let : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
    have : CompleteSpace (A ⧸ I) := QuotientAddGroup.completeSpace_right A I.toAddSubgroup
    have H : ∀ J : Ideal A, J = I.radical.closure → ∀ _ : IsClosed (J : Set A),
        letI : UniformSpace (A ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
        letI : IsUniformAddGroup (A ⧸ J) := isUniformAddGroup_of_addCommGroup
        letI : CompleteSpace (A ⧸ J) := QuotientAddGroup.completeSpace_right A J.toAddSubgroup
        IsPerfectoidTateRing p (A ⧸ J) := by
      rintro _ rfl _
      exact perfectoid_radical_quotient p I
    have hI : I.radical.closure = I :=
      (congrArg Ideal.closure hr.radical).trans (SetLike.coe_injective
        ((Ideal.coe_closure I).trans (show IsClosed (I : Set A) from inferInstance).closure_eq))
    have : IsPerfectoidTateRing p (A ⧸ I) := H I hI.symm inferInstance
    let e : (A ⧸ I) ≃+* Completion B := RingHom.quotientKerEquivOfSurjective (f := g) hg
    have he : Continuous e :=
      (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr hc
    have : (𝓤 (Completion B)).IsCountablyGenerated :=
      IsUniformAddGroup.uniformity_countably_generated
    let := e.toRingHom.toAlgebra
    let : ContinuousConstSMul (A ⧸ I) (Completion B) :=
      ⟨fun a ↦ (continuous_const (y := e a)).mul continuous_id⟩
    have ho : IsOpenMap e := (Algebra.linearMap (A ⧸ I) (Completion B)).isOpenMap_of_isTateRing
      e.surjective he.continuousAt
    exact IsPerfectoidTateRing.of_ringEquiv e he (e.toEquiv.continuous_symm_iff.mpr ho)

include hf in
theorem quotient_reduced [IsReduced B] : IsPerfectoidTateRing p (Completion B) := by
  have hr : (RingHom.ker f).IsRadical := by
    apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
    intro x hx
    exact IsReduced.eq_zero (x:=f x) ⟨2,by rw [←map_pow]; exact hx⟩
  apply (quotient_iff f hf p).mpr
  have h := (perfectoid_lattice p A).closed (RingHom.ker f)
  rw [hr.radical] at h
  exact h.2

end ScottishTwenty.Ordinary
end
