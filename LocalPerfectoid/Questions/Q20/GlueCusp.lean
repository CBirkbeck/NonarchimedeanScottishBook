module
public import LocalPerfectoid.Questions.Q20.CuspLimits
public import LocalPerfectoid.Questions.Q20.CuspCorrection

/-! # Simultaneous roots modulo a radical ideal from matching approximate solutions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i}
    {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}

variable [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]

theorem BaseCuts.glue_cusp (D : BaseCuts U V a z L R M) (hm : 0 ≤ M) (h : DetectsNorm a z)
    (hlr : ∀ i x, L i (a i x) = R i (a (i + 1) x)) (hE : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (b e w : A) (hw : z w ^ 2 = z b) (hw' : z w ^ 3 = z e)
    (hz : ∀ v, z v = 0 → Tendsto (fun i ↦ ‖a i v‖) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (J : Ideal A)
    (hd : ∀ v, z v = 0 → ∀ B : ℝ, 0 ≤ B → (∀ i, ‖a i v‖ ≤ B * c ^ i) → v ∈ J)
    (x : ∀ i, E i) (hx : ∀ i, L i (x i) = R i (x (i + 1)))
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i ^ 2 - a i b‖ ≤ B * c ^ i)
    (he : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i ^ 3 - a i e‖ ≤ B * c ^ i) :
    ∃ u : A, u ^ 2 - b ∈ J ∧ u ^ 3 - e ∈ J := by
  have dec (k : ℕ) (v : A) (hv : z w ^ k = z v)
      (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i ^ k - a i v‖ ≤ B * c ^ i) :
      Tendsto (fun i ↦ ‖x i ^ k - a i w ^ k‖) atTop (𝓝 0) := by
    obtain ⟨B, _, hB⟩ := h
    have ht : Tendsto (fun i : ℕ ↦ B * c ^ i) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul B
    have ht' := ht.add (hz (w ^ k - v) (by rw [map_sub, map_pow, hv, sub_self]))
    rw [add_zero] at ht'
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ht'
    rw [map_sub, map_pow, ← sub_sub_sub_cancel_right (x i ^ k) (a i w ^ k) (a i v)]
    exact (norm_sub_le ..).trans (add_le_add (hB i) le_rfl)
  have ht := cusp_limit hE x (fun i ↦ a i w) (dec 2 b hw hb) (dec 3 e hw' he)
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := D.glue_zero hm h (fun i ↦ x i - a i w)
    (by intro i; rw [map_sub, map_sub, hlr, hx]) ht
  have hu (i) : a i (r + w) = x i := by rw [map_add, hr', sub_add_cancel]
  have hmem (k : ℕ) (v : A) (hv : z w ^ k = z v)
      (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i ^ k - a i v‖ ≤ B * c ^ i) :
      (r + w) ^ k - v ∈ J := by
    obtain ⟨B, hB, hv'⟩ := h
    apply hd _ (by rw [map_sub, map_pow, map_add, hr, zero_add, hv, sub_self]) B hB
    intro i
    rw [map_sub, map_pow, hu]
    exact hv' i
  exact ⟨r + w, hmem 2 b hw hb, hmem 3 e hw' he⟩

end ScottishTwenty.Shell
end
