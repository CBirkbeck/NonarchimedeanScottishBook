module

public import LocalPerfectoid.Questions.Q25.StrictFamily
public import LocalPerfectoid.Questions.Q25.RankClear

/-! # Integral coordinate bounds from residual independence -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) {n : ℕ} (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    {I : Type} [Fintype I]

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "R" => Ideal.Quotient.mk (topologicallyNilpotentIdeal (Disc.Tate (Fin n) K))
local notation "ρ" => g.reductionMap isAffinoidAlgebra_tate hA

theorem orthogonal (v : I → powerBoundedSubring A)
    (hv : Independent (ρ).toRingHom (fun i ↦ r (v i))) (a : I → T) (i : I) :
    ‖a i‖ ≤ s (∑ j, g (a j) * (v j : A)) := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j ↦ s (a j)) ⟨i, Finset.mem_univ i⟩
  rw [← supSeminorm_eq_norm]
  refine (hk i (Finset.mem_univ i)).trans (not_lt.mp (fun hlt ↦ ?_))
  obtain ⟨b, hb, hba⟩ := EqualChar.normalise hT (a k) ((supSeminorm_nonneg _).trans_lt hlt)
  have hpos : 0 < s b := pos_of_mul_pos_left (hba.symm ▸ zero_lt_one) (supSeminorm_nonneg _)
  let w (j) : powerBoundedSubring T := ⟨b * a j, mem_powerBoundedSubring.mpr
    (hT.isPowerBounded_iff_supSeminorm_le_one.mpr
      ((hT.supSeminorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
        (hk j (Finset.mem_univ j)) hpos.le).trans_eq hba)))⟩
  have hn : s (g b * ∑ j, g (a j) * (v j : A)) < 1 := by
    refine (hA.supSeminorm_mul_le _ _).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (hT.supSeminorm_map_le hA g _)
      (supSeminorm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hlt hpos).trans_eq hba)
  have he : r (∑ j, g.powerBoundedMap hT hA (w j) * v j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mpr
    change s ((powerBoundedSubring A).subtype (∑ j, g.powerBoundedMap hT hA (w j) * v j)) < 1
    simpa only [map_sum, map_mul, Subring.coe_subtype, AlgHom.coe_powerBoundedMap,
      w, mul_assoc, Finset.mul_sum] using hn
  simp only [map_sum, map_mul, ← AlgHom.reductionMap_mk] at he
  have hz : R (w k) = 0 := hv (fun i ↦ R (w i)) he k
  exact hb.ge.not_gt (hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hz))

end ScottishTwentyFive.Eventual.Stable
end
