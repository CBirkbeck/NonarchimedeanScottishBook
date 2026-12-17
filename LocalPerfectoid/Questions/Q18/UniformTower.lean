module
public import LocalPerfectoid.Questions.Q18.Analytic
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization

/-! # Finite stages of a tower without uniformity assumptions

The analytic direct-limit topology induces the spectral topology on every stage.
This gives both uniformity of the uncompleted colimit and closed embeddings of
the uniformizations into the completed limit, even for nonreduced rings.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber Topology Filter UniformSpace
open scoped Pointwise

/-- The original power-bounded subring can replace the topologically nilpotent
elements in the zero-neighbourhood basis of the spectral topology. -/
theorem spectral_basis {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] {u : R} (hu : IsPseudoUniformizer u) :
    (𝓝 (0 : SpectralTop R)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ toSpectralTop R '' (u ^ n • (powerBoundedSubring R : Set R)) := by
  refine (SpectralTop.hasBasis_nhds_zero hu).to_hasBasis (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · refine ⟨n + 1, trivial, Set.image_mono ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x * u, (mem_powerBoundedSubring.mp hx).isTopologicallyNilpotent_mul
      hu.isTopologicallyNilpotent, ?_⟩
    change u ^ n * (x * u) = u ^ (n + 1) * x
    rw [pow_succ, mul_comm x, mul_assoc]
  · refine ⟨n, trivial, Set.image_mono ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent hx), rfl⟩

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)

def spectralLevel (i : ℕ) : SpectralTop (A i) →+* Col σ hi hπ :=
  (level σ hi hπ i).comp (toSpectralTop (A i)).symm.toRingHom

omit [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)] in
@[simp] theorem spectralLevel_apply (i : ℕ) (a : A i) :
    spectralLevel σ hi hπ i (toSpectralTop (A i) a) = level σ hi hπ i a := by
  simp [spectralLevel]

theorem spectral_preimage (i n : ℕ) :
    spectralLevel σ hi hπ i ⁻¹' (awayNhd (unit σ hi hπ) (Col σ hi hπ) n : Set _) =
      toSpectralTop (A i) ''
        (σ 0 i (Nat.zero_le _) π ^ n • (powerBoundedSubring (A i) : Set (A i))) := by
  rw [← preimage σ hi hπ i n]
  ext x
  obtain ⟨a, rfl⟩ := (toSpectralTop (A i)).surjective x
  rw [(toSpectralTop (A i)).injective.mem_set_image, Set.mem_preimage, Set.mem_preimage,
    spectralLevel_apply]

theorem spectral_embedding (i : ℕ) : IsEmbedding (spectralLevel σ hi hπ i) := by
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_,
    (injective σ hi hπ i).comp (toSpectralTop (A i)).symm.injective⟩
  have h₁ := spectral_basis (hπ.map (hi 0 i (Nat.zero_le _)).continuous)
  have h₂ := (basis σ hi hπ).comap (spectralLevel σ hi hπ i)
  ext s
  rw [h₁.mem_iff, h₂.mem_iff]
  simp only [spectral_preimage]

/-- A fixed multiple of every power-bounded element of the colimit belongs
to the original lattice. Uniformity of the stages is unnecessary. -/
theorem unit_mul_mem (x : Col σ hi hπ) (hx : IsPowerBounded x) :
    (unit σ hi hπ : Col σ hi hπ) * x ∈ lattice σ hi hπ := by
  obtain ⟨i, a, rfl⟩ := repr σ hi hπ x
  have ha : IsPowerBounded (toSpectralTop (A i) a) := by
    apply ScottishTwentyOne.Gauss.reflects_power_bounded _ (spectral_embedding σ hi hπ i)
    rwa [spectralLevel_apply]
  have hu := hπ.map (hi 0 i (Nat.zero_le _)).continuous
  have ht : IsTopologicallyNilpotent (a * σ 0 i (Nat.zero_le _) π) := by
    apply SpectralTop.isTopologicallyNilpotent_toSpectralTop_iff.mp
    rw [map_mul]
    exact ha.isTopologicallyNilpotent_mul
      (SpectralTop.isTopologicallyNilpotent_toSpectralTop_iff.mpr hu.isTopologicallyNilpotent)
  have hm := level_mem σ hi hπ i _ (mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent ht))
  rw [map_mul, compat, mul_comm] at hm
  exact hm

theorem uniform_col : IsUniform (Col σ hi hπ) := by
  have hu : IsUnit (unit σ hi hπ : Col σ hi hπ) := hπ.isUnit.map (level σ hi hπ 0)
  apply isUniform_iff.mpr
  apply ((isBounded_singleton (↑hu.unit⁻¹ : Col σ hi hπ)).mul
    (isBounded_subring_of_hasBasis (basis σ hi hπ))).subset
  intro x hx
  refine ⟨_, rfl, _, unit_mul_mem σ hi hπ x hx, ?_⟩
  change (↑hu.unit⁻¹ : Col σ hi hπ) * (↑(unit σ hi hπ) * x) = x
  rw [← mul_assoc, hu.val_inv_mul, one_mul]

/-- The closed stage in the completed tower is the uniformization. -/
def uniformInclusion (i : ℕ) : Uniformization (A i) →+* Limit σ hi hπ :=
  Completion.extensionHom
    ((Completion.coeRingHom : Col σ hi hπ →+* Limit σ hi hπ).comp (spectralLevel σ hi hπ i))
    ((Completion.continuous_coe _).comp (spectral_embedding σ hi hπ i).continuous)

@[simp] theorem uniformInclusion_apply (i : ℕ) (a : A i) :
    uniformInclusion σ hi hπ i (toUniformization (A i) a) = inclusion σ hi hπ i a := by
  rw [toUniformization_apply]
  exact (Completion.extensionHom_coe
    ((Completion.coeRingHom : Col σ hi hπ →+* Limit σ hi hπ).comp (spectralLevel σ hi hπ i))
    ((Completion.continuous_coe _).comp (spectral_embedding σ hi hπ i).continuous)
    (toSpectralTop (A i) a)).trans
      (congrArg (Completion.coeRingHom : Col σ hi hπ →+* Limit σ hi hπ)
        (spectralLevel_apply σ hi hπ i a))

theorem uniform_closed (i : ℕ) : IsClosedEmbedding (uniformInclusion σ hi hπ i) := by
  have he := AddMonoidHom.isUniformInducing_of_isInducing
    (spectral_embedding σ hi hπ i).isInducing
  have he' := (Completion.isUniformInducing_coe _).comp he
  exact (Completion.isUniformInducing_extension he').isUniformEmbedding.isClosedEmbedding

end ScottishEighteen.Analytic
