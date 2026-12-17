module
public import LocalPerfectoid.Questions.Q20.BoundedCorrection

/-! # Extending corrected Bézout solutions by zero -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i}
    {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}

private lemma decay_sub_mul (u y s : ∀ i, E i) (B : ℝ)
    (hu : Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0))
    (hy : Tendsto (fun i ↦ ‖y i‖) atTop (𝓝 0)) (hs : ∀ i, ‖s i‖ ≤ B) :
    Tendsto (fun i ↦ ‖u i - y i ^ 2 * s i‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun i ↦ ‖u i‖ + ‖y i‖ ^ 2 * B) atTop (𝓝 0) := by
    simpa using hu.add ((hy.pow 2).mul_const B)
  refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_) ht
  exact (norm_sub_le ..).trans (add_le_add le_rfl ((norm_mul_le ..).trans
    (mul_le_mul (by rw [sq, sq]; exact norm_mul_le ..) (hs _) (norm_nonneg _) (by positivity))))

variable [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]

theorem BaseCuts.glue_pair (D : BaseCuts U V a z L R M) (hm : 0 ≤ M) (h : DetectsNorm a z)
    (hlr : ∀ i x, L i (a i x) = R i (a (i + 1) x)) (d y t : A) (hd : z d = 0)
    (hy : Tendsto (fun i ↦ ‖a i y‖) atTop (𝓝 0)) (ht : Tendsto (fun i ↦ ‖a i t‖) atTop (𝓝 0))
    (u v s : ∀ i, E i) (B : ℝ) (hs : ∀ i, ‖s i‖ ≤ B)
    (hu : Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0)) (hv : Tendsto (fun i ↦ ‖v i‖) atTop (𝓝 0))
    (he : ∀ i, a i y ^ 2 * u i + a i t ^ 2 * v i = a i d)
    (h₁ : ∀ i, L i (a i t) ^ 2 * (L i (s i) - R i (s (i + 1))) = L i (u i) - R i (u (i + 1)))
    (h₂ : ∀ i, -(L i (a i y) ^ 2 * (L i (s i) - R i (s (i + 1)))) = L i (v i) - R i (v (i + 1))) :
    ∃ b e : A, y ^ 2 * b + t ^ 2 * e = d := by
  have H₁ (i) : L i (u i - a i t ^ 2 * s i) = R i (u (i + 1) - a (i + 1) t ^ 2 * s (i + 1)) := by
    simp only [map_sub, map_mul, map_pow, ← hlr]
    linear_combination -(h₁ i)
  have H₂ (i) : L i (v i - a i y ^ 2 * -s i) = R i (v (i + 1) - a (i + 1) y ^ 2 * -s (i + 1)) := by
    simp only [map_sub, map_mul, map_pow, map_neg, ← hlr]
    linear_combination -(h₂ i)
  obtain ⟨b, ⟨hb, hb'⟩, _⟩ := D.glue_zero hm h _ H₁
    (decay_sub_mul u (fun i ↦ a i t) s B hu ht hs)
  obtain ⟨e, ⟨he₀, he'⟩, _⟩ := D.glue_zero hm h _ H₂
    (decay_sub_mul v (fun i ↦ a i y) (fun i ↦ -s i) B hv hy (by simpa using hs))
  refine ⟨b, e, h.ext (by simp [hb, he₀, hd]) (fun i ↦ ?_)⟩
  simp only [map_add, map_mul, map_pow, hb', he']
  linear_combination he i

end ScottishTwenty.Shell
end
