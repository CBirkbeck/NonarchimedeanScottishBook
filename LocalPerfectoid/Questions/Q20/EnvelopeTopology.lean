module
public import LocalPerfectoid.Questions.Q20.TwentyTopology

/-! # Embedding of the base in the uniform completion of an integral extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Filter
open scoped Pointwise

variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [UniformSpace B] [IsTopologicalRing B]
    [Algebra A B] {w : powerBoundedSubring A}
    (hw : IsPseudoUniformizer (w : A))
    (H : (𝓝 (0 : B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))

local notation "j" => algebraMap A B
local notation "S" => powerBoundedSubring A

omit [UniformSpace B] [IsTopologicalRing B] in
lemma mem_nhd (n : ℕ) (x : B) : x ∈ awayNhd (parameter B w) B n ↔
    ∃ b : plus A B, j (w : A) ^ n * b.val = x := by
  rw [mem_awayNhd]
  simp only [map_mul, map_pow]
  rfl

omit [UniformSpace B] [IsTopologicalRing B] in
include hw in
lemma reflect_nhd (hi : Injective j) (n : ℕ) (x : A) :
    j x ∈ awayNhd (parameter B w) B n ↔ x ∈ (w : A) ^ n • (S : Set A) := by
  rw [mem_nhd, Set.mem_smul_set]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (hw.isUnit.pow n).dvd (a := x)
    rw [ha, map_mul, map_pow] at hb
    have he := ((hw.isUnit.map j).pow n).mul_right_inj.mp hb
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [← he]; exact b.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨a, hc ▸ c.property, ha.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨algebraMap (S) (plus A B) ⟨a, ha⟩, by
      change j (w : A) ^ n * j a = j ((w : A) ^ n * a)
      rw [map_mul, map_pow]⟩

include H hw in
theorem closed [IsUniform A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsUniformAddGroup B] (hi : Injective j) :
    IsClosedEmbedding (Completion.coeRingHom.comp j) := by
  have hf : IsUniformInducing j := by
    refine AddMonoidHom.isUniformInducing_of_isInducing
      (IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_)
    have hh := hw.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
      (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hw w.property)
    apply hh.eq_of_same_basis
    refine (H.comap j).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
    ext x
    rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]
    exact reflect_nhd hw hi n x
  exact ((Completion.isUniformInducing_coe _).comp hf).isUniformEmbedding.isClosedEmbedding

include H in
theorem cont (u : B →ₐ[A] B) : Continuous u := by
  apply continuous_of_continuousAt_zero u
  rw [ContinuousAt, map_zero]
  apply H.tendsto_iff H |>.mpr
  intro n _
  refine ⟨n, trivial, ?_⟩
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_nhd n x).mp hx
  have hh := (show IsIntegral (S) b.val from b.property).map (u.restrictScalars (S))
  exact (mem_nhd n _).mpr ⟨⟨u b.val, hh⟩, by rw [map_mul, map_pow, u.commutes]⟩

end ScottishTwenty.Envelope
end
