module
public import LocalPerfectoid.Questions.Q20.EnvelopeCyclic
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import LocalPerfectoid.Questions.Q20.CompleteAction
public import LocalPerfectoid.Questions.Q20.CyclicGroup
public import LocalPerfectoid.Questions.Q20.Scaled

/-! # A perfectoid cover built from a cyclic algebra, including ramification -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] (hu : IsUnit (p : A))

local notation "G" => Multiplicative (ZMod p)

include hu in
theorem cover (hi : Injective (algebraMap A B))
    (g : B →ₐ[A] B) (hg : ∀ z, g^[p] z = z)
    (hf : ∀ z, g z = z → ∃ a, z = algebraMap A B a) :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧ Nonempty (B →ₐ[A] P) := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  obtain ⟨C, _, _, _, j, v, hC, _, hv, hv', _, _, H⟩ := prime hu hi g hg hf
  obtain ⟨w, hw⟩ := exists_parameter A
  let := localize C w hw
  let : UniformSpace C := awayUniformSpace (parameter C w) C
  let : IsUniformAddGroup C := isUniformAddGroup_awayUniformSpace (π := parameter C w)
  let : IsTopologicalRing C := isTopologicalRing_awayTopology (π := parameter C w)
  have h₀ := hasBasis_nhds_zero_awayTopology (π := parameter C w) (A := C)
  let : IsTateRing C := isTateRing_of_hasBasis h₀
  have hP : IsPerfectoidTateRing p (Completion C) := (H w hw).2
  let f := (Completion.coeRingHom : C →+* Completion C).comp (algebraMap A C)
  let := f.toAlgebra
  have he : IsClosedEmbedding f := closed hw h₀ hC
  obtain ⟨u, hc, hv₀, hu₀, hfix⟩ := complete_action hu v hv hv' (cont h₀ v) he.isClosed_range
  have hfa (a : A) : u (algebraMap A (Completion C) a) = algebraMap A (Completion C) a :=
    (hv₀ _).trans (congrArg Completion.coeRingHom (v.commutes a))
  obtain ⟨act, hcont, hsm, hInv⟩ := action u hu₀ hc hfa hfix
  let ρ : B →ₐ[A] Completion C :=
    { Completion.coeRingHom.comp j.toRingHom with
      commutes' := fun a ↦ congrArg Completion.coeRingHom (j.commutes a) }
  exact ⟨Completion C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hP, f.toAlgebra, act, hcont, hsm, hInv,
    he.isEmbedding, ⟨ρ⟩⟩

end ScottishTwenty.Envelope
end
