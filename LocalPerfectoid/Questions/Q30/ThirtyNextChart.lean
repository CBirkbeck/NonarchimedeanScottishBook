module

public import LocalPerfectoid.Questions.Q30.ThirtyNext

/-!
# Recovering a half-annulus from the rational chart

An exact bounded difference map at a cut lets us express each global
element as a polynomial in the chart coordinate with small coefficients
on the entire annulus. The coefficient bound is uniform in the degree.
One endpoint shrinks the inverse coordinate and the other has norm one
on the overlap. Together with density this identifies the two completions
in the ordinary annulus example for Problem 30.
-/

@[expose] public section
namespace ScottishThirty.Patching
open Filter Topology

section Difference
variable {𝕜 A B C D : Type} [NontriviallyNormedField 𝕜] [CommRing A]
    [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 C] [NormedAlgebra 𝕜 D]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]

/-- Uniform lifts of the scalar difference. -/
theorem bounded_difference {l : A →+* B} {r : A →+* C}
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖ := by
  let P : B →L[𝕜] D := ⟨p.toLinearMap, hp.continuous⟩
  let Q : C →L[𝕜] D := ⟨q.toLinearMap, hq.continuous⟩
  let L : (B × C) →L[𝕜] D := P.comp (.fst 𝕜 B C) - Q.comp (.snd 𝕜 B C)
  have hl : Function.Surjective L := by
    intro d
    obtain ⟨b, c, he⟩ := H.diff d
    exact ⟨(b, c), he⟩
  obtain ⟨M, _, hM⟩ := L.exists_preimage_norm_le hl
  refine ⟨max M 1, le_max_right _ _, fun d ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := hM d
  have h := hy'.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _))
  erw [Prod.norm_def] at h
  exact ⟨y.1, y.2, hy, (max_le_iff.mp h).1, (max_le_iff.mp h).2⟩

end Difference

section Chart
variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
    [NormedCommRing C] [NormedCommRing D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- The global restrictions are dense on the right half. -/
theorem Cut.dense_right (H : Cut l r p q) (hp : DenseRange p)
    (M : ℝ) (hM : 1 ≤ M)
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖) :
    DenseRange r := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  intro c
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := hp.exists_dist_lt (q c) (div_pos hε hm)
  rw [dist_comm, dist_eq_norm, lt_div_iff₀' hm] at hb
  obtain ⟨v, w, h, _, hw⟩ := hd (p b - q c)
  have h' : p (b - v) = q (c - w) := by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h.symm
  obtain ⟨x, _, hx⟩ := H.glue _ _ h'
  exact ⟨r x, Set.mem_range_self _, by rw [hx, dist_eq_norm, sub_sub_cancel]; exact hw.trans_lt hb⟩

/-- A telescoping polynomial with coefficients bounded independently
of degree, even when the norm of x on the left half is arbitrarily large. -/
theorem Cut.chart_bound (H : Cut l r p q)
    (hn : ∀ x, ‖x‖ ≤ max ‖l x‖ ‖r x‖)
    (hq : ∀ x, ‖q x‖ ≤ ‖x‖) (M : ℝ) (hM : 1 ≤ M)
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖)
    (u v : A) (hu : u * v = 1) (hv : ‖p (l v)‖ ≤ 1)
    (decay : ∀ (x : A) (ε : ℝ), ‖r x‖ < ε → ∃ N : ℕ, 0 < N ∧ ‖l (v ^ N * x)‖ ≤ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : A) (ε : ℝ), ‖r x‖ < ε →
      ∃ (N : ℕ) (a : ℕ → A), ∑ i ∈ Finset.range N, u ^ i * a i = x ∧ ∀ i, ‖a i‖ ≤ K * ε := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  let R := max ‖l u‖ ‖r u‖
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨(R + 1) * M, mul_pos (add_pos_of_nonneg_of_pos hR zero_lt_one) hm, ?_⟩
  intro x ε hε
  obtain ⟨N, hN, hN'⟩ := decay x ε hε
  have he : 0 < ε := (norm_nonneg _).trans_lt hε
  have heM : ε ≤ M * ε := le_mul_of_one_le_left he.le hM
  have h0 : 0 ≤ M * ε := he.le.trans heM
  let t (i : ℕ) := p (l (v ^ i * x))
  have ht (i : ℕ) : ‖t i‖ ≤ ε := by
    have hs : ‖t 0‖ ≤ ε := by
      simp only [t, pow_zero, one_mul, H.comm]
      exact (hq _).trans hε.le
    cases i with
    | zero => exact hs
    | succ i =>
      have h : ‖p (l v) ^ (i + 1)‖ ≤ 1 :=
        (norm_pow_le' _ (Nat.succ_pos i)).trans (pow_le_one₀ (norm_nonneg _) hv)
      have ht' : t (i + 1) = p (l v) ^ (i + 1) * t 0 := by
        simp only [t, map_mul, map_pow, pow_zero, one_mul]
      rw [ht']
      exact (norm_mul_le_of_le h hs).trans (one_mul ε).le
  have lift (i : ℕ) : ∃ b c, p b - q c = t i ∧ ‖b‖ ≤ M * ε ∧ ‖c‖ ≤ M * ε ∧
      (i = 0 → b = 0 ∧ c = -r x) ∧ (i = N → b = l (v ^ N * x) ∧ c = 0) := by
    by_cases hi : i = 0
    · subst i
      refine ⟨0, -r x, ?_, by rw [norm_zero]; exact h0, ?_, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
      · simp only [t, map_zero, map_neg, sub_neg_eq_add, zero_add, pow_zero, one_mul, H.comm]
      · rw [norm_neg]
        exact hε.le.trans heM
      · exact fun h ↦ absurd h hN.ne
    by_cases hi' : i = N
    · subst i
      exact ⟨_, 0, by rw [map_zero, sub_zero], hN'.trans heM, by rw [norm_zero]; exact h0,
        fun h ↦ absurd h hi, fun _ ↦ ⟨rfl, rfl⟩⟩
    obtain ⟨b, c, hbc, hb, hc⟩ := hd (t i)
    have h := mul_le_mul_of_nonneg_left (ht i) hm.le
    exact ⟨b, c, hbc, hb.trans h, hc.trans h, fun h ↦ absurd h hi, fun h ↦ absurd h hi'⟩
  choose b c hbc hb hc hstart hend using lift
  have hglue (i : ℕ) :
      p (l u * b (i + 1) - b i) = q (r u * c (i + 1) - c i) := by
    have hstep : p (l u) * t (i + 1) = t i := by
      simp only [t, ← map_mul, pow_succ', ← mul_assoc, hu, one_mul]
    rw [← hbc, ← hbc, mul_sub] at hstep
    rw [map_sub, map_sub, map_mul, map_mul, ← H.comm, sub_eq_sub_iff_sub_eq_sub]
    exact hstep
  choose a ha ha' using fun i ↦ H.glue _ _ (hglue i)
  obtain ⟨hb₀, hc₀⟩ := hstart 0 rfl
  obtain ⟨hbN, hcN⟩ := hend N rfl
  refine ⟨N, a, H.sep _ _ ?_ ?_, ?_⟩
  · rw [map_sum]
    simp only [map_mul, map_pow, ha, mul_sub, ← mul_assoc, ← pow_succ]
    rw [Finset.sum_range_sub (fun i ↦ l u ^ i * b i), hb₀, hbN, mul_zero, sub_zero,
      ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
  · rw [map_sum]
    simp only [map_mul, map_pow, ha', mul_sub, ← mul_assoc, ← pow_succ]
    rw [Finset.sum_range_sub (fun i ↦ r u ^ i * c i), hc₀, hcN, mul_zero, pow_zero,
      one_mul, sub_neg_eq_add, zero_add]
  · intro i
    refine (hn _).trans ?_
    rw [ha, ha', mul_assoc, add_mul, one_mul]
    exact max_le ((norm_sub_le ..).trans (add_le_add
      (norm_mul_le_of_le (le_max_left _ _) (hb _)) (hb _)))
      ((norm_sub_le ..).trans (add_le_add
        (norm_mul_le_of_le (le_max_right _ _) (hc _)) (hc _)))

end Chart
end ScottishThirty.Patching
