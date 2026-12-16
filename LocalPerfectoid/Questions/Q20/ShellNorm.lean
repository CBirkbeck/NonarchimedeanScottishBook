module
public import LocalPerfectoid.Questions.Q02.SpectralModel
public import LocalPerfectoid.Questions.Q20.BoundaryProduct

/-! # The spectral norm attached to a prescribed unit and radius -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber ScottishBook.Question02.Graph

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 270000

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [IsUniform A] {π : A} (hπ : IsPseudoUniformizer π)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

/-- The ring of definition is the full ring of power-bounded elements. -/
def normDatum : TateNormDatum A where
  ringOfDefinition := powerBoundedSubring A
  isOpen_ringOfDefinition := isOpen_powerBoundedSubring A
  isBounded_ringOfDefinition :=
    (IsUniform.isBounded_setOf_isPowerBounded (A := A)).subset
      (fun _ hx ↦ mem_powerBoundedSubring.mp hx)
  pseudoUniformizer := hπ.isUnit.unit
  isTopologicallyNilpotent_pseudoUniformizer := hπ.isTopologicallyNilpotent
  pseudoUniformizer_mem := mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent)
  radius := c
  radius_pos := hc
  radius_lt_one := hc'

variable [T2Space A] [IsUniformAddGroup A]

/-- Install the spectral norm without changing the ring or its uniformity.
This applies to any separated uniform Tate ring, even the zero ring. -/
abbrev normalized : NormedCommRing A := spectralModel (normDatum hπ hc hc')

theorem normalized_ultra : letI := normalized hπ hc hc'; IsUltrametricDist A :=
  ultra_spectral (normDatum hπ hc hc')

theorem normalized_pow : letI := normalized hπ hc hc'; IsPowMul (‖·‖ : A → ℝ) :=
  pow_spectral (normDatum hπ hc hc')

theorem normalized_one : letI := normalized hπ hc hc'; ‖(1:A)‖ ≤ 1 :=
  (spectralSeminorm_le_tateNorm (normDatum hπ hc hc') _).trans (tateNorm_one_le _)

theorem normalized_mul : letI := normalized hπ hc hc'; ∀ x : A, ‖π*x‖ = c * ‖x‖ :=
  spectralSeminorm_pseudoUniformizer_mul (normDatum hπ hc hc')

/-- The two scale inequalities are meaningful for an empty affinoid as
well. The value of the unit field is definitionally π. -/
def normalized_scale : letI := normalized hπ hc hc'; Scale A c := by
  letI := normalized hπ hc hc'
  refine ⟨hπ.isUnit.unit,?_,?_⟩
  · have h := normalized_mul hπ hc hc' 1
    rw [mul_one] at h
    exact h.trans_le (mul_le_of_le_one_right hc.le (normalized_one hπ hc hc'))
  · have h := normalized_mul hπ hc hc' (↑hπ.isUnit.unit⁻¹ : A)
    rw [show π * (↑hπ.isUnit.unit⁻¹ : A) = 1 from Units.mul_inv hπ.isUnit.unit] at h
    rw [← one_div c,le_div_iff₀ hc,mul_comm,←h]
    exact normalized_one hπ hc hc'

end ScottishTwenty.Shell
end
