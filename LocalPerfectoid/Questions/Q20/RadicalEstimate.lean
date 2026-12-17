module
public import LocalPerfectoid.Questions.Q20.ExtensionZero

/-! # A pointwise characterization of the radical of a principal ideal

The quantitative power criterion takes place in the original perfectoid
Tate ring. In particular the conclusion is algebraic, whether or not the
principal ideal or its radical is closed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
    [IsTateRing A] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (π : Aˣ) (hπ : IsTopologicallyNilpotent (π : A))

include hc hπ in
omit [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] [Fact p.Prime]
  [IsPerfectoidTateRing p A] in
private lemma multiplier_bound (x : A) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : MulRingSeminorm A,
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c → v x ≤ K := by
  have ht : Tendsto (fun n : ℕ ↦ (π : A) ^ n * x) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun n : ℕ ↦ (π : A) ^ n) atTop (𝓝 0) from hπ).mul_const x
  obtain ⟨n, hn⟩ := (ht.eventually_mem
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem)).exists
  refine ⟨(c ^ n)⁻¹, by positivity, fun v hv he ↦ ?_⟩
  have h : v ((π : A) ^ n * x) ≤ 1 := hv ⟨_, hn⟩
  rw [map_mul, map_pow, he] at h
  rwa [← one_div, le_div_iff₀ (pow_pos hc _), mul_comm]

include p hc hc' hπ

/-- A single positive exponent and a single constant, valid at every
normalized multiplicative seminorm, characterize the algebraic radical. -/
theorem radical_iff_power_estimate (d y : A) :
    y ∈ (Ideal.span {d}).radical ↔
      ∃ (C : ℕ) (K : ℝ), 0 < C ∧ 0 < K ∧
        ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
          (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c →
          v y ^ C ≤ K * v d := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((Ideal.span {d}).mul_mem_right y hC)
    obtain ⟨K, hK, h⟩ := multiplier_bound hc π hπ b
    refine ⟨C + 1, K, Nat.succ_pos _, hK, fun v _ _ hv he ↦ ?_⟩
    rw [← map_pow, pow_succ, hb, map_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h v hv he) (apply_nonneg _ _)
  rintro ⟨C, K, hC, hK, h⟩
  exact ⟨C + 1, extend_zero_power_mul p hc hc' π hπ d y hC hK.le h⟩

/-- A positive real exponent suffices, without a bound on d or y. -/
theorem radical_of_rpow_estimate (d y : A) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c → v y ≤ K * v d ^ δ) :
    y ∈ (Ideal.span {d}).radical := by
  obtain ⟨C, hC⟩ := exists_nat_gt δ⁻¹
  have hC' : 0 < C := by exact_mod_cast ((inv_pos.mpr hδ).trans hC)
  have he : 0 ≤ δ * C - 1 := sub_nonneg.mpr
    (by rw [← div_le_iff₀' hδ, one_div]; exact hC.le)
  obtain ⟨M, hM, hm⟩ := multiplier_bound hc π hπ d
  refine ⟨C + 1, extend_zero_power_mul p hc hc' π hπ d y hC'
    (K := K ^ C * M ^ (δ * C - 1)) (by positivity) ?_⟩
  intro v hv ht hb hπ'
  have hd := apply_nonneg v d
  apply (pow_le_pow_left₀ (apply_nonneg _ _) (h v hv ht hb hπ') C).trans
  rw [mul_pow, ← Real.rpow_mul_natCast hd, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK _)
  calc
    _ = v d ^ (δ * C - 1) * v d := by
      have eq := Real.rpow_add_of_nonneg hd he (show (0 : ℝ) ≤ 1 from zero_le_one)
      rwa [sub_add_cancel, Real.rpow_one] at eq
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd (hm v hb hπ') he) hd

end ScottishTwenty.Shell.Regions
end
