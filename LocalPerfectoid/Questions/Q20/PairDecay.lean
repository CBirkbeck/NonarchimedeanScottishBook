module
public import LocalPerfectoid.Questions.Q20.GluePair

/-! # Quantitative decay of Bézout solutions and their transition scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {c : ℝ} (hc : 0 < c) (hc' : c < 1)

include hc hc' in
private theorem decay_scalar {C : ℕ} (hC : 32 ≤ C) (i : ℕ) :
    c⁻¹ ^ (4 * (2 * i + 4) + 2) * c ^ (C * i) ≤ c⁻¹ ^ 18 * c ^ (24 * i) := by
  have h : c ^ (C * i) ≤ c ^ (8 * i + 24 * i) := pow_le_pow_of_le_one hc.le hc'.le
    (by rw [← add_mul]; exact Nat.mul_le_mul_right i hC)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c⁻¹ ^ (4 * (2 * i + 4) + 2))).trans_eq ?_
  rw [show 4 * (2 * i + 4) + 2 = 18 + 8 * i by omega, pow_add, pow_add c, inv_pow c (8 * i),
    mul_assoc, ← mul_assoc (c ^ (8 * i))⁻¹, inv_mul_cancel₀ (by positivity), one_mul]

include hc in
private theorem decay_jump (i : ℕ) :
    c⁻¹ ^ (2 * (2 * i + 4)) * (c⁻¹ ^ 18 * c ^ (24 * i)) = c⁻¹ ^ 26 * c ^ (20 * i) := by
  rw [← mul_assoc, ← pow_add, show 2 * (2 * i + 4) + 18 = 26 + 4 * i by omega,
    show 24 * i = 4 * i + 20 * i by omega, pow_add, pow_add c, inv_pow c (4 * i),
    mul_assoc, ← mul_assoc (c ^ (4 * i))⁻¹, inv_mul_cancel₀ (by positivity), one_mul]

include hc hc' in
private theorem decay_rate (m k : ℕ) (hk : 0 < k) :
    Tendsto (fun i : ℕ ↦ c⁻¹ ^ m * c ^ (k * i)) atTop (𝓝 0) := by
  simpa only [pow_mul, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hc.le k)
      (pow_lt_one₀ hc.le hc' hk.ne')).const_mul (c⁻¹ ^ m)

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i}
    {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}
variable [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]
    [∀ i, IsUltrametricDist (F i)]

include hc hc' in
theorem BaseCuts.bezout_of_estimates (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (h : DetectsNorm a z) (hlr : ∀ i x, L i (a i x) = R i (a (i + 1) x))
    (hr : ∀ i x, ‖R i x‖ ≤ ‖x‖) (d y t : A) (hd : z d = 0)
    {C : ℕ} (hC : 32 ≤ C)
    (hx : ∀ i, ‖a i d‖ ≤ c ^ (C * i)) (hy : ∀ i, max ‖a i y‖ ‖a i t‖ ≤ c ^ i)
    (hp : ∀ i, ∃ u v : E i, a i y ^ 2 * u + a i t ^ 2 * v = a i d ∧
        max ‖u‖ ‖v‖ ≤ c⁻¹ ^ (4 * (2 * i + 4) + 2) * ‖a i d‖)
    (hw : ∀ i (u v : F i), L i (a i y) ^ 2 * u + L i (a i t) ^ 2 * v = 0 →
      ∃ w : F i, L i (a i t) ^ 2 * w = u ∧ -(L i (a i y) ^ 2 * w) = v ∧
        ‖w‖ ≤ c⁻¹ ^ (2 * (2 * i + 4)) * max ‖u‖ ‖v‖)
    (hsplit : ∀ μ : ∀ i, F i, Tendsto (fun i ↦ ‖μ i‖) atTop (𝓝 0) →
      ∃ (s : ∀ i, E i) (B : ℝ), (∀ i, ‖s i‖ ≤ B) ∧ ∀ i, L i (s i) - R i (s (i + 1)) = μ i) :
    ∃ b e : A, y ^ 2 * b + t ^ 2 * e = d := by
  choose u v he hb using hp
  have hb' (i) : max ‖u i‖ ‖v i‖ ≤ c⁻¹ ^ 18 * c ^ (24 * i) :=
    (hb i).trans ((mul_le_mul_of_nonneg_left (hx i) (by positivity)).trans
    (decay_scalar hc hc' hC i))
  let δ (r : ∀ i, E i) (i) := L i (r i) - R i (r (i + 1))
  have hδ (i) : L i (a i y) ^ 2 * δ u i + L i (a i t) ^ 2 * δ v i = 0 := by
    have h₁ := congrArg (L i) (he i)
    have h₂ := congrArg (R i) (he (i + 1))
    simp only [map_add, map_mul, map_pow, ← hlr] at h₁ h₂
    unfold δ
    linear_combination h₁ - h₂
  choose μ h₁ h₂ h₃ using fun i ↦ hw i _ _ (hδ i)
  have hdif (r : ∀ i, E i) (h : ∀ i, ‖r i‖ ≤ c⁻¹ ^ 18 * c ^ (24 * i)) (i) :
      ‖δ r i‖ ≤ c⁻¹ ^ 18 * c ^ (24 * i) := by
    unfold δ
    rw [sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le ((D.edge_le ..).trans (h _)) ?_)
    rw [norm_neg]
    exact (hr ..).trans ((h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hc.le hc'.le (by omega)) (by positivity)))
  have hu (i) := (le_max_left ..).trans (hb' i)
  have hv (i) := (le_max_right ..).trans (hb' i)
  have hμ : Tendsto (fun i ↦ ‖μ i‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (decay_rate hc hc' 26 20 (by decide))
    rw [← decay_jump hc]
    exact (h₃ i).trans (mul_le_mul_of_nonneg_left
      (max_le (hdif u hu i) (hdif v hv i)) (by positivity))
  obtain ⟨s, B, hs, hs'⟩ := hsplit μ hμ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc'
  have hl := decay_rate hc hc' 18 24 (by decide)
  exact D.glue_pair hm h hlr d y t hd
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (le_max_left ..).trans (hy i)) ht)
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (le_max_right ..).trans (hy i)) ht)
    u v s B hs (squeeze_zero (fun _ ↦ norm_nonneg _) hu hl)
    (squeeze_zero (fun _ ↦ norm_nonneg _) hv hl) he
    (fun i ↦ by rw [hs']; exact h₁ i) (fun i ↦ by rw [hs']; exact h₂ i)

end ScottishTwenty.Shell
end
