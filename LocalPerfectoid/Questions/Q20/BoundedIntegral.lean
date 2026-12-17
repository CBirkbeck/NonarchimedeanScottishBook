module

public import LocalPerfectoid.Questions.Q20.EnvelopeTopology

/-! # Recovering perfectoidness from the integral lattice topology

A complete Hausdorff uniform Tate algebra whose power-bounded elements
are precisely those integral over the base power-bounded subring already
realizes the uniform completion in Question 20.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Pointwise

variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [Fact p.Prime] {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

/-- Retain the original integral-lattice basis when passing to the model. -/
private theorem integral_model (h : PerfectoidCompletion B w p hw) :
    ∃ (T : Type) (_ : CommRing T) (_ : UniformSpace T) (_ : IsUniformAddGroup T)
      (_ : IsTopologicalRing T) (_ : IsTateRing T) (_ : CompleteSpace T)
      (_ : T2Space T) (_ : IsPerfectoidTateRing p T) (i : B →+* T), DenseRange i ∧
        ((𝓝 (0 : T)).comap i).HasBasis (fun _ : ℕ ↦ True)
          (fun n ↦ (awayNhd (parameter B w) B n : Set B)) := by
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have HB := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis HB
  let f : B →+* Completion B := Completion.coeRingHom
  refine ⟨Completion B, _, _, _, _, _, _, _, h.2, f, Completion.denseRange_coe, ?_⟩
  have he : 𝓝 (0 : B) = (𝓝 (0 : Completion B)).comap f := by
    rw [← map_zero f]
    exact (Completion.isUniformInducing_coe B).isInducing.nhds_eq_comap 0
  rwa [← he]

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniform B]

/-- If the canonical integral lattice is exactly the power-bounded subring,
the given topology agrees with its localization topology. -/
theorem perfectoid_of_integral_lattice (h : PerfectoidCompletion B w p hw)
    (hc : Continuous (algebraMap A B))
    (hi : ∀ x : B, IsIntegral (powerBoundedSubring A) x ↔ IsPowerBounded x) :
    IsPerfectoidTateRing p B := by
  obtain ⟨D, _, _, _, _, _, _, _, _, f, hd, hb⟩ := integral_model h
  have hm := hw.map hc
  have hp : algebraMap A B (w : A) ∈ powerBoundedSubring B :=
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
      hm.isTopologicallyNilpotent)
  have hB := hm.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring B) IsUniform.isBounded_powerBoundedSubring hm hp)
  have hf : IsUniformInducing f := by
    apply AddMonoidHom.isUniformInducing_of_isInducing
    apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    apply hB.eq_of_same_basis
    refine hb.congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
    ext x
    rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition, SetLike.mem_coe, Envelope.mem_nhd,
      Set.mem_smul_set]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b.val, mem_powerBoundedSubring.mpr ((hi _).mp b.property), hb⟩,
      fun ⟨b, hb, hx⟩ ↦ ⟨⟨b, (hi b).mpr (mem_powerBoundedSubring.mp hb)⟩, hx⟩⟩
  have he := hf.isUniformEmbedding.isClosedEmbedding
  have hs : Surjective f := fun y ↦ by
    have hy := hd y
    rwa [he.isClosed_range.closure_eq] at hy
  let e := RingEquiv.ofBijective f ⟨he.injective, hs⟩
  have he' : Continuous e.symm := he.isInducing.continuous_iff.mpr (by
    change Continuous (e ∘ e.symm)
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]
    exact continuous_id)
  exact IsPerfectoidTateRing.of_ringEquiv e.symm he' he.continuous

end ScottishTwenty.Ordinary
end
