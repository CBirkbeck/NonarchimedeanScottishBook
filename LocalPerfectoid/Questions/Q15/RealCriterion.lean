module
public import LocalPerfectoid.Questions.Q15.Negative
public import LocalPerfectoid.Questions.Q15.GeometricObstruction
public import LocalPerfectoid.Questions.Q15.Positive

/-! # Problem 15 for full real value group, including incomplete fields -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace

variable {V K : Type} [CommRing V] [NontriviallyNormedField K]

theorem dvd_iff_norm (ι : V →+* K) (hi : Function.Injective ι)
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v, ι v = x) (x y : V) :
    x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖ := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hv _).mpr ⟨z, rfl⟩)
  intro h
  by_cases hx : ι x = 0
  · rw [hx, norm_zero] at h
    have hy : y = 0 := hi ((norm_le_zero_iff.mp h).trans (map_zero ι).symm)
    rw [hy]
    exact dvd_zero _
  obtain ⟨z, hz⟩ := (hv (ι y / ι x)).mp (by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hx)]
    exact h)
  exact ⟨z, hi (by rw [map_mul, hz, mul_div_cancel₀ _ hx])⟩

end ScottishFifteen

namespace LocalPerfectoid.ScottishBook
open TauCeti UniformSpace ScottishFifteen

theorem problem15_iff (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [Algebra V K] [IsFractionRing V K]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x)
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) :
    IsCoherentRing (WittVector p V) ↔ SphericallyCompleteSpace (Completion K) := by
  refine ⟨fun hc ↦ ?_, fun _ ↦ problem15 p V K hv hK⟩
  by_contra h
  have hi := IsFractionRing.injective V K
  have hd := dvd_iff_norm (algebraMap V K) hi hv
  have : ValuationRing V := ValuationRing.iff_dvd_total.mpr ⟨fun a b ↦ by
    rw [hd, hd]
    exact le_total _ _⟩
  obtain ⟨D⟩ := geometric_obstruction (algebraMap V K) p hi hv hd hK h
  exact D.not_coherent hc

end LocalPerfectoid.ScottishBook
end
