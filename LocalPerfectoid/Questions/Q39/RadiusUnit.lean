module
public import LocalPerfectoid.Questions.Q39.BoundaryUnit

/-! # The intrinsic unit test at arbitrary positive radii -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (π : Disc K r →ₐ[K] B) (hc : Continuous π) (hs : Function.Surjective π)
include hc hs

/-- On an affinoid domain which is not a field, the algebraic unit test
recovers the power-bounded subring even for non-strict presentations. -/
theorem radius_unitBound_iff [IsDomain B] (hpos : ¬ IsField B) {x : B} :
    UnitBound x ↔ IsPowerBounded x := by
  let := IsTateRing.of_normedAlgebra K B
  refine ⟨fun hx ↦ ?_, Boundary.unitBound_of_bounded⟩
  obtain ⟨ι, hi, _, v, hna, hreg, hpb, htn⟩ := radius_boundary r π hc hs
  let := Fintype.ofFinite ι
  rw [hpb]
  intro j
  by_contra! hj
  obtain ⟨d, hd, hu⟩ := Ring.exists_not_isUnit_of_not_isField hpos
  obtain ⟨w, l, hw, ht⟩ := IsTateRing.exists_isTopologicallyNilpotent_pow_mul d
  let a := w ^ l * d
  have ha : a ≠ 0 := mul_ne_zero (hw.isUnit.pow l).ne_zero hd
  obtain ⟨b, hb⟩ := hx (fun i ↦ a ^ (i + 1)) (Fintype.card ι)
  obtain ⟨i, hi, m, hm, hne, he⟩ := Boundary.avoid v hreg a ha ((htn a).mp ht) b hj
  have h := (Boundary.exterior v hna hreg hpb htn (hb i hi m hm) hne j he).1
  have hp : IsUnit (a ^ (i + 1)) := isUnit_of_mul_isUnit_left h
  rw [pow_succ] at hp
  exact hu (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hp))

/-- On an affinoid field, any one of the boundary norms suffices. -/
theorem radius_field [IsDomain B] (hf : IsField B) :
    ∃ v : MulRingSeminorm B, (∀ x, x ≠ 0 → v x ≠ 0) ∧
      ∀ x, IsPowerBounded x ↔ v x ≤ 1 := by
  let := IsTateRing.of_normedAlgebra K B
  obtain ⟨ι, hi, ⟨k⟩, v, hna, hreg, hpb, htn⟩ := radius_boundary r π hc hs
  let := Fintype.ofFinite ι
  refine ⟨v k, hreg k, fun x ↦ ⟨fun h ↦ (hpb x).mp h k, fun hx ↦ (hpb x).mpr fun j ↦ ?_⟩⟩
  by_contra! hj
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have ht := (htn w).mp hw.isTopologicallyNilpotent
  obtain ⟨i, _, m, _, hne, he⟩ := Boundary.avoid v hreg w hw.isUnit.ne_zero ht 1 hj
  simp only [Units.val_one, one_mul] at hne he
  have hu : IsUnit (1 - w ^ (i + 1) * x ^ m) := isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel fun h ↦
    hne j (by rw [← sub_eq_zero.mp h, map_one]))
  have hg := (Boundary.exterior v hna hreg hpb htn hu hne j he).2 k
  rw [map_mul, map_pow, map_pow] at hg
  exact hg.not_ge ((mul_le_of_le_one_right (pow_nonneg (apply_nonneg _ _) _)
    (pow_le_one₀ (apply_nonneg _ _) hx)).trans (pow_le_one₀ (apply_nonneg _ _) (ht k).le))

end ScottishThirtyNine.Charts.Intrinsic
end
