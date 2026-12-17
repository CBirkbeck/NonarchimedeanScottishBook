module
public import LocalPerfectoid.Questions.Q20.CuspDistance

/-! # Correcting the roots of a cusp equation over an infinite sequence of charts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i}
    {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}

variable {c : ℝ} (hc : 0 < c) (hc' : c < 1)
variable [∀ i, IsUltrametricDist (F i)]

include hc hc' in
theorem cusp_transition (hlr : ∀ i x, L i (a i x) = R i (a (i + 1) x))
    (hl : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hr : ∀ i x, ‖R i x‖ ≤ ‖x‖)
    (hf : ∀ i, IsPowMul (‖·‖ : F i → ℝ))
    (b e : A) (x : ∀ i, E i)
    (hx : ∀ i, max ‖x i ^ 2 - a i b‖ ‖x i ^ 3 - a i e‖ ≤ c ^ (36 * i)) (i : ℕ) :
    ‖L i (x i) - R i (x (i + 1))‖ ≤ c ^ (9 * i) := by
  have h (u : A) (k : ℕ) (h : ∀ j, ‖x j ^ k - a j u‖ ≤ c ^ (36 * j)) :
      ‖L i (x i) ^ k - R i (x (i + 1)) ^ k‖ ≤ c ^ (36 * i) := by
    apply cusp_sub (z := L i (a i u))
    · rw [← map_pow, ← map_sub]
      exact (hl ..).trans (h i)
    · rw [hlr, ← map_pow, ← map_sub]
      exact (hr ..).trans ((h _).trans (pow_le_pow_of_le_one hc.le hc'.le (by omega)))
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← pow_mul, show 9 * i * 4 = 36 * i by omega]
  exact cusp_distance (hf i) (pow_le_one₀ hc.le hc'.le)
    (h b 2 fun j ↦ (le_max_left ..).trans (hx j))
    (h e 3 fun j ↦ (le_max_right ..).trans (hx j))

include hc hc' in
omit [∀ (i : ℕ), IsUltrametricDist (F i)] in
private theorem jump_bound (x : ∀ i, F i) (hx : ∀ i, ‖x i‖ ≤ c ^ (9 * i))
    (u : ∀ i, F i) (hu : ∀ i, ‖u i‖ ≤ c⁻¹ ^ (4 * (2 * i + 4) + 2) * ‖x i‖) :
    Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ ↦ c⁻¹ ^ 18 * c ^ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul
      (c⁻¹ ^ 18)
  refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_) ht
  refine (hu i).trans ((mul_le_mul_of_nonneg_left (hx i) (by positivity)).trans_eq ?_)
  rw [show 4 * (2 * i + 4) + 2 = 18 + 8 * i by
    omega, show 9 * i = 8 * i + i by omega, pow_add, pow_add c,
    inv_pow c (8 * i), mul_assoc, ← mul_assoc (c ^ (8 * i))⁻¹, inv_mul_cancel₀ (by positivity),
    one_mul]

include hc hc' in
omit [∀ (i : ℕ), IsUltrametricDist (F i)] in
theorem cusp_correction [∀ i, IsUltrametricDist (E i)]
    (hlr : ∀ i x, L i (a i x) = R i (a (i + 1) x))
    (y t : A) (hy : ∀ i, max ‖a i y‖ ‖a i t‖ ≤ c ^ i)
    (hp : ∀ i (w : F i), ∃ u v : F i, L i (a i y) ^ 2 * u + L i (a i t) ^ 2 * v = w ∧
        max ‖u‖ ‖v‖ ≤ c⁻¹ ^ (4 * (2 * i + 4) + 2) * ‖w‖)
    (hsplit : ∀ μ : ∀ i, F i, Tendsto (fun i ↦ ‖μ i‖) atTop (𝓝 0) →
      ∃ (s : ∀ i, E i) (B : ℝ), (∀ i, ‖s i‖ ≤ B) ∧ ∀ i, L i (s i) - R i (s (i + 1)) = μ i)
    (x : ∀ i, E i) (hx : ∀ i, ‖L i (x i) - R i (x (i + 1))‖ ≤ c ^ (9 * i)) :
    ∃ (X : ∀ i, E i) (K : ℝ), 1 ≤ K ∧ (∀ i, L i (X i) = R i (X (i + 1))) ∧
      ∀ i, ‖X i - x i‖ ≤ K * c ^ i := by
  let δ (i) := L i (x i) - R i (x (i + 1))
  choose u v he hb using fun i ↦ hp i (δ i)
  obtain ⟨s, B, hs, es⟩ := hsplit u (jump_bound hc hc' δ hx u fun i ↦ (le_max_left ..).trans (hb i))
  obtain ⟨r, D, hr, er⟩ := hsplit v (jump_bound hc hc' δ hx v fun i ↦ (le_max_right ..).trans
    (hb i))
  let K := max 1 (max B D)
  refine ⟨fun i ↦ x i - (a i y ^ 2 * s i + a i t ^ 2 * r i), K, le_max_left .., ?_, ?_⟩
  · intro i
    have h := he i
    rw [← es, ← er] at h
    unfold δ at h
    simp only [map_sub, map_add, map_mul, map_pow, ← hlr]
    linear_combination -h
  intro i
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, mul_comm K]
  have aux (b w : E i) (hb : ‖b‖ ≤ c ^ i) (hw : ‖w‖ ≤ K) : ‖b ^ 2 * w‖ ≤ c ^ i * K :=
    (norm_mul_le ..).trans (mul_le_mul ((norm_pow_le' _ (by decide : 0 < 2)).trans
      (by rw [sq]; exact (mul_le_of_le_one_right (norm_nonneg _)
        (hb.trans (pow_le_one₀ hc.le hc'.le))).trans hb)) hw (norm_nonneg _) (by positivity))
  exact (norm_add_le_max ..).trans (max_le
    (aux _ _ ((le_max_left ..).trans (hy i)) ((hs i).trans (le_max_of_le_right (le_max_left ..))))
    (aux _ _ ((le_max_right ..).trans (hy i))
      ((hr i).trans (le_max_of_le_right (le_max_right ..)))))

end ScottishTwenty.Shell
end
