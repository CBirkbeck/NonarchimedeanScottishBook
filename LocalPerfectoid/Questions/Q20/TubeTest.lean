module
public import LocalPerfectoid.Questions.Q20.TubeFraction
public import LocalPerfectoid.Questions.Q20.TubeApproximation
public import LocalPerfectoid.Questions.Q20.ClosePurity
public import LocalPerfectoid.Questions.Q20.RationalPoints
public import TauCeti.RingTheory.Huber.Continuous.ValuativeCriterion

/-! # The integral bound on a tube, including valuations of higher rank -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open TauCeti TauCeti.Perfectoid TauCeti.Huber TauCeti.ValuationSpectrum Function Filter Topology
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (L : Subalgebra M K) [hK : IsLocalization.Away π K]
include hK

local notation "v" => (algebraMap M L π)
local notation "j" => (algebraMap M K)

theorem away : IsLocalization.Away v K := by
  refine IsLocalization.Away.mk _ (IsLocalization.Away.algebraMap_isUnit π) ?_ ?_
  · intro x
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj π x
    exact ⟨n, algebraMap M L a, h⟩
  · exact fun a b h ↦ ⟨0, congrArg _ (Subtype.ext h)⟩

lemma regular : v ∈ (L : Type)⁰ :=
  mem_nonZeroDivisors_of_injective (show Injective (algebraMap L K) from
    fun _ _ h ↦ Subtype.ext h) (IsLocalization.Away.algebraMap_isUnit π).mem_nonZeroDivisors

include hd in
theorem test {x : K} (hx :
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ),
      (∀ b ∈ L, w b ≤ 1) → w (j π) < 1 →
      (∀ b : M, w (j b) ≠ 0 → ∃ n : ℕ, ∀ c : M, w (j ((p : M) ^ n * c)) < w (j b)) → w x ≤ 1) :
    IsIntegral L x := by
  have := away (π := π) L
  let : UniformSpace K := awayUniformSpace v K
  let : IsTopologicalRing K := isTopologicalRing_awayTopology (π := v)
  have H := hasBasis_nhds_zero_awayTopology (π := v) (A := K)
  have : IsTateRing K := isTateRing_of_hasBasis H
  have hπ := (isPseudoUniformizer_algebraMap_of_hasBasis H).isTopologicallyNilpotent
  have ho : IsOpen (L.toSubring : Set K) := isOpen_subring_of_hasBasis (S := L.toSubring) H
  apply isIntegral_of_forall_continuous_valuation_le_one ho
  intro W hW hb
  let w := W.valuation
  have hw := (isContinuous_def _).mp hW
  have hu (a : K) (ha : a ∈ L) : w a ≤ 1 := by
    simpa only [map_one] using (valuation_le_iff W _ _).mpr (hb a ha)
  apply (valuation_le_iff _ _ _).mp
  rw [map_one]
  apply hx _ w hu (hw.lt_one_of_isTopologicallyNilpotent hπ)
  intro b h
  have h₀ : w 0 < w (j b) := by rw [map_zero]; exact pos_of_ne_zero h
  obtain ⟨n, hn⟩ :=
    (hπ.eventually_mem ((Valuation.isContinuous_def.mp hw (j b)).mem_nhds h₀)).exists
  have hd' := (dvd_pow_self π hp.out.ne_zero).trans hd
  obtain ⟨t, ht⟩ := hd'
  refine ⟨n, fun c ↦ ?_⟩
  rw [ht, mul_pow, mul_assoc, map_mul, map_pow, map_mul w, map_pow w]
  rw [← map_pow w]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hu _ (L.algebraMap_mem (t ^ n * c)))) hn

end ScottishTwenty.Purity.Tube
end
