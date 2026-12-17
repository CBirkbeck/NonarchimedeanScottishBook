module
public import LocalPerfectoid.Questions.Q20.DecayCorrection
public import Mathlib.Analysis.Normed.Ring.Basic

/-! # Weighted Laurent splitting for null families -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, NormedCommRing (F i)] [∀ i, IsUltrametricDist (F i)]
  (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)

abbrev adj := diff (fun i ↦ (L i).toAddMonoidHom) (fun i ↦ (R i).toAddMonoidHom)

/-- Ordinary Laurent splitting on the union of the first i+2 shells
and a weight decaying towards the next boundary imply a uniform
solution on null families. The multiplier can vary at every cut. -/
theorem weighted (hL : ∀ i, Continuous (L i)) (hR : ∀ i, Continuous (R i))
    (hL' : ∀ i z, ‖L i z‖ ≤ ‖z‖)
    {M K θ : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (ht : 0 ≤ θ) (hq : θ * (M * K) < 1)
    (split : ∀ (i : ℕ) (w : F i), ∃ x : ∀ j, E j, (∀ j, ‖x j‖ ≤ M * ‖w‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj L R x j = 0) ∧ adj L R x i = w)
    (weight : ∀ i, ∃ (a : ∀ j, E j) (b : F i),
      (∀ j, ‖a j‖ ≤ 1) ∧ (∀ j, j ≤ i → L j (a j) = R j (a (j + 1))) ∧
      L i (a i) * b = 1 ∧ ‖b‖ ≤ K ∧ ‖L (i + 1) (a (i + 1))‖ ≤ θ)
    (z : ∀ i, F i) (hz : Tendsto (fun i ↦ ‖z i‖) atTop (𝓝 0))
    {B : ℝ} (hb : ∀ i, ‖z i‖ ≤ B) :
    ∃ x : ∀ j, E j, adj L R x = z ∧ (∀ j, ‖x j‖ ≤ (M * K) * B) ∧
      Tendsto (fun j ↦ ‖x j‖) atTop (𝓝 0) := by
  refine correct (fun i ↦ (L i).toAddMonoidHom) (fun i ↦ (R i).toAddMonoidHom)
    hL hR (mul_nonneg hm hk) (mul_nonneg ht (mul_nonneg hm hk))
    hq ?_ z hz hb
  intro i w
  obtain ⟨a, b, ha, he, hi, hb', hl⟩ := weight i
  obtain ⟨x, hx, hf, hg, hu⟩ := split i (b * w)
  let y (j) := a j * x j
  have hn (j) : ‖x j‖ ≤ M * K * ‖w‖ := by
    rw [mul_assoc]
    exact (hx j).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hb' (norm_nonneg w))) hm)
  have hy (j) (hj : j ≤ i) : adj L R y j = L j (a j) * adj L R x j := by
    change L j (a j * x j) - R j (a (j + 1) * x (j + 1)) =
      L j (a j) * (L j (x j) - R j (x (j + 1)))
    rw [map_mul, map_mul, ← he j hj, mul_sub]
  refine ⟨y, fun j ↦ (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (hn j)), ?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold y
    rw [hf j hj, mul_zero]
  · intro j hj
    change adj L R y j = 0
    rw [hy j hj.le, hg j hj, mul_zero]
  · change adj L R y i = w
    rw [hy _ le_rfl, hu, ← mul_assoc, hi, one_mul]
  · change ‖L (i + 1) (a (i + 1) * x (i + 1)) - R (i + 1) (a (i + 2) * x (i + 2))‖ ≤ _
    rw [hf (i + 2) (by omega), mul_zero, map_zero, sub_zero, map_mul, mul_assoc θ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul hl ((hL' _ _).trans (hn _)) (norm_nonneg _) ht)

end ScottishTwenty.Shell
end
