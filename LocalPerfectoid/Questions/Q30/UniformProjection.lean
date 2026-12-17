module

public import LocalPerfectoid.Questions.Q30.OrdNoeth
public import LocalPerfectoid.Questions.Q30.Scalar
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization

/-!
# Uniformizing the graph

Frobenius kills all nonempty coefficients. Projection to the empty
coefficient reflects topological nilpotence, so the spectral topology
is exactly the topology induced from the ordinary annulus.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty
open TauCeti TauCeti.Huber Filter Topology UniformSpace
open scoped Pointwise

namespace Graph

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    {G : Tests R} (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem scalar_norm_pow (x : RingOf G) :
    ‖x ^ p‖ = ‖scalar G x ^ p‖ := by
  refine le_antisymm ?_ ?_
  · change ‖((Interval.globalEquiv G) (x ^ p)).val‖ ≤ _
    rw [map_pow]
    apply Ambient.norm_le
    intro s
    rw [Interval.coeff_pow p]
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  rw [← map_pow]
  exact at_le ∅ _

theorem scalar_pow_norm (h : IsPowMul (‖·‖ : R → ℝ)) (x : RingOf G) :
    ‖x ^ p‖ = ‖scalar G x‖ ^ p :=
  (scalar_norm_pow p x).trans (h _ hp.out.pos)

include p in
theorem scalar_nilpotent (x : RingOf G) :
    IsTopologicallyNilpotent (scalar G x) ↔ IsTopologicallyNilpotent x := by
  rw [← isTopologicallyNilpotent_pow_iff hp.out.ne_zero,
    ← isTopologicallyNilpotent_pow_iff (a := x) hp.out.ne_zero]
  change Tendsto (fun n : ℕ ↦ (scalar G x ^ p) ^ n) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ ↦ (x ^ p) ^ n) atTop (𝓝 0)
  conv_lhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  have he (n : ℕ) : ‖(x ^ p) ^ n‖ = ‖(scalar G x ^ p) ^ n‖ := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm p n, pow_mul, scalar_norm_pow p, map_pow, pow_mul]
  exact tendsto_congr (fun n ↦ (he n).symm)

end Graph

namespace Graph

variable {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] [CommRing R] [UniformSpace R]
  [IsTopologicalRing R] [IsTateRing R] [IsUniform R]

/-- A continuous map reflecting topological nilpotence carries the
spectral topology of the source to the subspace topology. -/
theorem spectral_inducing (f : A →+* R) (hf : Continuous f)
    (ht : ∀ x, IsTopologicallyNilpotent (f x) ↔ IsTopologicallyNilpotent x) :
    IsInducing (f.comp (toSpectralTop A).symm.toRingHom) := by
  apply (SpectralTop.isHomeomorph_toSpectralTop_iff.mpr
    (inferInstance : IsUniform R)).isInducing.of_comp_iff.mp
  rw [show (toSpectralTop R) ∘ (f.comp (toSpectralTop A).symm.toRingHom) =
      ⇑(SpectralTop.map f) by
    funext x
    obtain ⟨z, rfl⟩ := (toSpectralTop A).surjective x
    simp [SpectralTop.map_apply]]
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨u, rfl⟩ := hπ.isUnit
  have he (n : ℕ) :
      SpectralTop.map f ⁻¹' (toSpectralTop R ''
        (f u ^ n • {x : R | IsTopologicallyNilpotent x})) =
      toSpectralTop A '' ((u : A) ^ n • {x : A | IsTopologicallyNilpotent x}) := by
    ext z
    obtain ⟨x, rfl⟩ := (toSpectralTop A).surjective z
    rw [Set.mem_preimage, SpectralTop.map_apply,
      (toSpectralTop R).injective.mem_set_image, (toSpectralTop A).injective.mem_set_image]
    constructor
    · rintro ⟨y, hy, he⟩
      change f u ^ n * y = f x at he
      refine ⟨↑(u ^ n)⁻¹ * x, (ht _).mp ?_, ?_⟩
      · rw [map_mul, ← he, ← map_pow, ← mul_assoc, ← map_mul, ← Units.val_pow_eq_pow_val,
          Units.inv_mul, map_one, one_mul]
        exact hy
      · change (u : A) ^ n * _ = _
        rw [← Units.val_pow_eq_pow_val, ← mul_assoc, Units.mul_inv, one_mul]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, (ht _).mpr hy, by simp [smul_eq_mul]⟩
  ext s
  rw [(SpectralTop.hasBasis_nhds_zero hπ).mem_iff,
    ((SpectralTop.hasBasis_nhds_zero (hπ.map hf)).comap (SpectralTop.map f)).mem_iff]
  simp only [he]

variable [IsUniformAddGroup R] [T2Space R] [CompleteSpace R]

theorem homeomorph_lift (f : A →+* R) (hf : Continuous f)
    (ht : ∀ x, IsTopologicallyNilpotent (f x) ↔ IsTopologicallyNilpotent x)
    (hd : DenseRange f) : IsHomeomorph (Uniformization.lift f hf) := by
  have hi := AddMonoidHom.isUniformInducing_of_isInducing (spectral_inducing f hf ht)
  let e := f.comp (toSpectralTop A).symm.toRingHom
  have he : Continuous e := (spectral_inducing f hf ht).continuous
  let g : Uniformization A →+* R := Completion.extensionHom e he
  have hc : IsClosedEmbedding g :=
    (Completion.isUniformInducing_extension hi).isUniformEmbedding.isClosedEmbedding
  have hg : g = Uniformization.lift f hf := by
    apply Uniformization.ringHom_ext hc.continuous (Uniformization.continuous_lift f hf)
    rw [Uniformization.lift_comp_toUniformization]
    ext x
    rw [RingHom.comp_apply, toUniformization_apply]
    exact (Completion.extensionHom_coe e he _).trans (by simp [e])
  rw [hg] at hc
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hc.isEmbedding, fun y ↦ ?_⟩
  apply closure_minimal _ hc.isClosed_range (hd y)
  rintro _ ⟨x, rfl⟩
  exact ⟨toUniformization A x, Uniformization.lift_toUniformization f hf x⟩

end Graph

namespace Annulus
open Graph Radii
variable (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

local instance baseTate : IsTateRing (Base F) := tate_ordinary _ _ _
local instance baseUniform : IsUniform (Base F) := uniform_ordinary _ a_le_b

theorem graph_pow_norm (x : A F) : ‖x ^ p‖ = ‖scalar (tests F) x‖ ^ p := by
  have : Nontrivial (Base F) := NormOneClass.nontrivial
  have : CharP (Base F) p := charP_of_injective_ringHom (c (k := Residue F) a b).injective p
  exact scalar_pow_norm p (norm_pow_mul _ a_le_b) x

theorem scalar_continuous : Continuous (scalar (tests F)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x ↦ by rw [one_mul]; exact at_le ∅ x)

variable [PerfectRing F p]
include p in
theorem scalar_lift_homeomorph : IsHomeomorph
    (Uniformization.lift (scalar (tests F)) (scalar_continuous F)) := by
  have : Nontrivial (Base F) := NormOneClass.nontrivial
  have : CharP (Base F) p := charP_of_injective_ringHom (c (k := Residue F) a b).injective p
  exact homeomorph_lift _ (scalar_continuous F) (scalar_nilpotent p) (scalar_dense p)

/-- Uniform completion of the concrete graph forgets the derivative conditions
and recovers the ordinary Laurent annulus with its original topology. -/
def uniformizationEquiv : Uniformization (A F) ≃+* Base F :=
  RingEquiv.ofBijective _ (scalar_lift_homeomorph F p).bijective

theorem uniformizationEquiv_homeomorph : IsHomeomorph (uniformizationEquiv F p) :=
  scalar_lift_homeomorph F p

@[simp] theorem uniformizationEquiv_apply (x : A F) :
    uniformizationEquiv F p (toUniformization (A F) x) = scalar (tests F) x :=
  Uniformization.lift_toUniformization _ _ _

end Annulus
end ScottishThirty
