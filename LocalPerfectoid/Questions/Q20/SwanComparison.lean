module
public import LocalPerfectoid.Questions.Q20.ConductorClosed
public import LocalPerfectoid.Questions.Q20.OrdinarySurjective
public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.TwentyMain

/-! # The continuous comparison with the uniform completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity

variable (p : ℕ) [Fact p.Prime]
    {A B E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Module.Finite A B]
    {w : powerBoundedSubring A}

/-- Retain the exact lattice topology in the description of the dense map. -/
theorem model (hw : IsPseudoUniformizer (w : A)) (hs : SwanSeminormal B) :
    ∃ (T : Type) (_ : CommRing T) (_ : UniformSpace T) (_ : IsUniformAddGroup T)
      (_ : IsTopologicalRing T) (_ : IsTateRing T) (_ : CompleteSpace T)
      (_ : T2Space T) (_ : IsPerfectoidTateRing p T) (i : B →+* T), DenseRange i ∧
        ((𝓝 (0 : T)).comap i).HasBasis (fun _ : ℕ ↦ True)
          (fun n ↦ (awayNhd (parameter B w) B n : Set B)) := by
  have H := LocalPerfectoid.ScottishBook.problem20 p A B hs w hw
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have HB := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis HB
  let f : B →+* Completion B := Completion.coeRingHom
  refine ⟨Completion B, _, _, _, _, _, _, _, H.2, f, Completion.denseRange_coe, ?_⟩
  have he : 𝓝 (0 : B) = (𝓝 (0 : Completion B)).comap f := by
    rw [← map_zero f]
    exact (Completion.isUniformInducing_coe B).isInducing.nhds_eq_comap 0
  rwa [← he]

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [IsModuleTopology A B] [CommRing E] [UniformSpace E] [IsTopologicalRing E]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsUniformAddGroup B] in
theorem continuous_comparison (hw : IsPseudoUniformizer (w : A))
    (f : B →+* E) (hb : ((𝓝 (0 : E)).comap f).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (parameter B w) B n : Set B))) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero, tendsto_iff_comap]
  refine hb.ge_iff.mpr fun n _ ↦ ?_
  have hu := (hw.isUnit.map (algebraMap A B)).pow n
  have h₁ := (Content.plus_integral (A := A) (B := B)).isOpen.mem_nhds
    (SetLike.coe_mem (0 : plus A B))
  have h₂ : Tendsto (fun b : B ↦ (↑hu.unit⁻¹ : B) * b) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun b : B ↦ (↑hu.unit⁻¹ : B) * b) (𝓝 0) (𝓝 ((↑hu.unit⁻¹ : B) * 0)) :=
      (continuous_const.mul continuous_id').tendsto 0
    rwa [mul_zero] at ht
  refine mem_of_superset (h₂ h₁) ?_
  intro b h
  refine (Envelope.mem_nhd (A := A) (w := w) n b).mpr ⟨⟨_, h⟩, ?_⟩
  exact Units.mul_inv_cancel_left hu.unit b

end ScottishTwenty.Ordinary
end
