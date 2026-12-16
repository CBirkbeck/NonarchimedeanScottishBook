module
public import LocalPerfectoid.Questions.Q20.GroupCompletion
public import LocalPerfectoid.Questions.Q20.Scaled
public import LocalPerfectoid.Questions.Q20.SwanLimit

/-! # Completion of a finite-group algebra as a perfectoid splitting cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G]

set_option maxHeartbeats 1200000 in
theorem cover (hi : Injective (algebraMap A B)) {w : powerBoundedSubring A}
    {hw : IsPseudoUniformizer (w:A)} (H : PerfectoidCompletion B w p hw) :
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
  have h₀ := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis h₀
  have hP : IsPerfectoidTateRing p (Completion B) := H.2
  have : IsReduced (Completion B) := IsPerfectoidTateRing.isReduced p
  let i := (Completion.coeRingHom : B →+* Completion B)
  let f := i.comp (algebraMap A B)
  let := f.toAlgebra
  have hc : IsClosedEmbedding f := Envelope.closed hw h₀ hi
  let u := fun s : G ↦ MulSemiringAction.toAlgHom A B s
  let k := fun s : G ↦ i.comp (u s).toRingHom
  have hk (s : G) : Continuous (k s) :=
    (Completion.continuous_coe B).comp (Envelope.cont h₀ (u s))
  let v := fun s : G ↦ Completion.extensionHom (k s) (hk s)
  have hv (s : G) : Continuous (v s) := Completion.continuous_extension
  have he (s : G) (x : B) : v s (i x) = i (s • x) := Completion.extensionHom_coe _ _ _
  obtain ⟨act,hcont,hsm,hInv,_⟩ := complete_action (A := A) G i Completion.denseRange_coe
    (fun _ ↦ rfl) v hv he (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p) hc
  let ρ : B →ₐ[A] Completion B := {i with commutes' := fun _ ↦ rfl}
  exact ⟨Completion B,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hP,f.toAlgebra,act,hcont,hsm,hInv,
    hc.isEmbedding,⟨ρ⟩⟩

end ScottishTwenty.Ordered
end
