module

public import LocalPerfectoid.Questions.Q39.RadiusModel

/-! # Strong noetherianity of affinoid algebras at arbitrary real radii

A continuous module retraction lifts coefficientwise to the Gauss algebra
in any finite number of variables. Extension of ideals then reflects
inclusions. Apply this to the constant coefficient of the Laurent series
extension over the enlarged field.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Affinoid
open TauCeti TauCeti.Huber Filter Topology

/-- A retraction as modules suffices to descend noetherianity. -/
theorem retract_noetherian {R S : Type} [CommRing R] [CommRing S]
    (i : R →+* S) (r : S →+ R) (hr : ∀ x, r (i x) = x)
    (hl : ∀ x y, r (i x * y) = x * r y) [IsNoetherianRing S] : IsNoetherianRing R := by
  have reflect (I J : Ideal R) (h : I.map i ≤ J.map i) : I ≤ J := by
    let U : Ideal S :=
      { carrier := {y | ∀ z, r (y * z) ∈ J}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy z
          rw [add_mul, map_add]
          exact J.add_mem (hx z) (hy z)
        smul_mem' := by
          intro a y hy z
          rw [smul_eq_mul, mul_comm a, mul_assoc]
          exact hy _ }
    have hu : J.map i ≤ U := Ideal.map_le_iff_le_comap.mpr fun x hx z ↦ by
      rw [hl]
      exact J.mul_mem_right _ hx
    intro x hx
    have hx' : r (i x * 1) ∈ J := hu (h (Ideal.mem_map_of_mem i hx)) 1
    rwa [mul_one, hr] at hx'
  have hm : StrictMono (Ideal.map i) := fun I J hij ↦ lt_of_le_not_ge
    (Ideal.map_mono hij.le) (fun h ↦ hij.not_ge (reflect J I h))
  exact isNoetherianRing_iff.mpr (isNoetherian_iff.mpr hm.wellFoundedGT)

section Gauss
open _root_.MvPowerSeries TauCeti.MvPowerSeries

local notation "G" n : max A : max => _root_.MvPowerSeries.IsRestricted.subring
  (R := A) (fun _ : Fin n ↦ 1)

variable {A D : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing D] [IsUltrametricDist D]

/-- A continuous additive projection applied to all coefficients. -/
def gaussProjection (n : ℕ) (r : D →+ A) (hr : Continuous r) : G n D →+ G n A where
  toFun f := ⟨(fun i ↦ r (MvPowerSeries.coeff i f.val) : MvPowerSeries (Fin n) A), by
    have h : Tendsto (fun i ↦ MvPowerSeries.coeff i f.val) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        have hh : MvPowerSeries.IsRestricted (fun _ : Fin n ↦ 1) f.val := f.property
        simpa [MvPowerSeries.IsRestricted] using hh)
    have hr' : Tendsto r (𝓝 0) (𝓝 0) := by simpa using hr.tendsto 0
    change MvPowerSeries.IsRestricted (fun _ : Fin n ↦ 1) _
    simpa [MvPowerSeries.IsRestricted, coeff_apply] using!
      tendsto_zero_iff_norm_tendsto_zero.mp (hr'.comp h)⟩
  map_zero' := Subtype.ext (MvPowerSeries.ext fun i ↦ by
    change r (MvPowerSeries.coeff i (0 : MvPowerSeries (Fin n) D)) = MvPowerSeries.coeff i 0
    simp)
  map_add' f g := Subtype.ext (MvPowerSeries.ext fun i ↦ by
    change r (MvPowerSeries.coeff i (f.val + g.val)) = r (MvPowerSeries.coeff i f.val) + r
      (MvPowerSeries.coeff i g.val)
    rw [map_add, map_add])

theorem coeff_gaussProjection {n : ℕ} (r : D →+ A) (hr : Continuous r)
    (f : G n D) (i : Fin n →₀ ℕ) :
    MvPowerSeries.coeff i (gaussProjection n r hr f).val = r (MvPowerSeries.coeff i f.val) := rfl

/-- Strong noetherianity descends along any bounded homomorphism with
a continuous module retraction. -/
theorem strong_retract [CompleteSpace A] [CompleteSpace D] (i : A →+* D)
    {C : ℝ} (hi : ∀ a, ‖i a‖ ≤ C * ‖a‖)
    (h : LocalPerfectoid.ScottishBook.LinearlySplit i) [IsStronglyNoetherian D] :
    IsStronglyNoetherian A := by
  obtain ⟨_, r, hr, h₁, hl⟩ := h
  have he (a : A) : r (i a) = a := by simpa [h₁] using hl a 1
  constructor
  intro n
  have : IsNoetherianRing (G n D) :=
    isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv
  suffices IsNoetherianRing (G n A) from
    isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv.symm
  apply retract_noetherian (restrictedMap i hi) (gaussProjection n r hr)
  · intro x
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro d
    rw [coeff_gaussProjection, coe_restrictedMap, coeff_map, he]
  intro x y
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  rw [coeff_gaussProjection, Subring.coe_mul, Subring.coe_mul,
    coe_restrictedMap, coeff_mul, coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_map, hl, coeff_gaussProjection]

end Gauss

open ScottishThirtyTwo.Laurent
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (π : Disc K r →ₐ[K] B) (hc : Continuous π) (hs : Function.Surjective π)

include hc hs in
theorem radius_strong : IsStronglyNoetherian B := by
  obtain ⟨I, hI⟩ := (valueSpace K).exists_isCompl
  let := field hI.disjoint
  let := over hI.disjoint B
  have := (strict_quotient r hI π hc hs).isStronglyNoetherian
  exact strong_retract (C := 1) (c I) (by simp [norm_c]) (ScottishThirtyTwo.Laurent.split I)

include hc hs in
theorem radius_sheafy :
    letI := IsTateRing.of_normedAlgebra K B
    IsSheafyRing B := by
  let := IsTateRing.of_normedAlgebra K B
  have := radius_strong r π hc hs
  exact isSheafyRing_of_isStronglyNoetherian

end ScottishThirtyNine.Charts.Affinoid
end
