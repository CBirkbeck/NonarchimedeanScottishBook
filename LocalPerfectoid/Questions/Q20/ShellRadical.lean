module
public import LocalPerfectoid.Questions.Q20.ShellBounds

/-! # Closed and algebraic radical membership via Laurent shell decay -/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped TauCeti.TopCommRingCat

private lemma shell_rate {c B : ℝ} (hc : 0 < c) (C i : ℕ) :
    (c ^ (C * (i + 1)))⁻¹ * (B * c ^ i) ^ (C + 1) = ((c ^ C)⁻¹ * B ^ (C + 1)) * c ^ i := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm i (C + 1), Nat.mul_add, Nat.mul_one,
    Nat.add_mul, Nat.one_mul, pow_add, pow_add, mul_inv_rev]
  have hci := (pow_pos hc (C * i)).ne'
  calc
    _ = ((c ^ C)⁻¹ * B ^ (C + 1)) * c ^ i * ((c ^ (C * i))⁻¹ * c ^ (C * i)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hci, mul_one, pow_succ, pow_one]

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π : A))

/-- A section zero on the closed fibre tends to zero uniformly on all
shells approaching that fibre. The shell widths need not be bounded. -/
theorem of_zero_fibre (ht : Tendsto n atTop atTop) (x : A) (hx : z d x = 0) :
    letI := normE p hc hc' P π d n hπ
    Tendsto (fun i ↦ ‖a P π d n i x‖) atTop (𝓝 0) := by
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' d
  let := normE p hc hc' P π d n hπ
  let f := a P π d n
  have hnorm (i : ℕ) (b : A) : ‖f i b‖ ≤ ‖b‖ :=
    ((detect_norm p hc hc' P π d n hπ ht b _).mp le_rfl).2 i
  have hclosed : x ∈ closure ((Ideal.span {d}).radical : Set A) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he := half_pos hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hclosed (ε / 2) he
  rw [dist_eq_norm] at hxy
  obtain ⟨m, hm⟩ := (show y ∈ (Ideal.span {d}).radical from hy)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp
    (show y ^ (m + 1) ∈ Ideal.span {d} by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hm)
  have hlim : Tendsto (fun i ↦ ‖f i d‖ * ‖b‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (annulus_tendsto p hc hc' P π d n hπ ht).mul_const ‖b‖
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos he (m + 1)))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hpow : ‖f i y‖ ^ (m + 1) ≤ ‖f i d‖ * ‖b‖ := by
    have hp := gauge_pow p π hπ hc hc' _ (annulus_open P π d n i)
    rw [← hp (f i y) (Nat.succ_pos m), ← map_pow, hb, map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hnorm i b) (norm_nonneg _))
  have hy' := (pow_lt_pow_iff_left₀ (norm_nonneg _) he.le (Nat.succ_ne_zero m)).mp
    (hpow.trans_lt hi)
  have hxy' : ‖f i x - f i y‖ < ε / 2 := by rw [← map_sub]; exact (hnorm _ _).trans_lt hxy
  exact (norm_le_norm_sub_add (f i x) (f i y)).trans_lt
    ((add_lt_add hxy' hy').trans_eq (add_halves ε))

/-- The inverse of d on the annulus has norm bounded by the inverse
of the inner radius, also for the first annulus. -/
lemma annulus_inverse_bound (i : ℕ) :
    letI := normE p hc hc' P π d n hπ
    ∃ y : E P π d n i, a P π d n i d * y = 1 ∧ ‖y‖ ≤ (c ^ (n i))⁻¹ := by
  let := normE p hc hc' P π d n hπ
  refine ratio_inv hc hc' π d (a P π d n i)
    (gaugeScale p π hπ hc hc' _ (annulus_open P π d n i))
    (gauge_pow p π hπ hc hc' _ (annulus_open P π d n i)) rfl _ ?_
  obtain ⟨w, hw, hu⟩ := (base_exterior P π d (n i)).2.1
  let k := annulus_outer P π d n i
  refine ⟨res k w, ?_, hu.map_of_isTateRing (res_cont k).continuousAt⟩
  have h := congrArg (res k) hw
  rwa [map_mul, res_apply, map_one] at h

variable (x : A) {C : ℕ} (hC : 0 < C) (hz : z d x = 0) {B : ℝ} (hB : 0 ≤ B)
  (h : let n := fun j : ℕ ↦ C * (j + 1)
       letI := normE p hc hc' P π d n hπ
       ∀ i, ‖a P π d n i x‖ ≤ B * c ^ i)

include p hc hc' P π hπ hC hz hB h

set_option maxRecDepth 7500 in
/-- Geometric decay at scale C gives divisibility with exponent C+1.
The quotient tends to zero, so we may extend by zero across the fibre. -/
theorem divides_of_shell_decay : x ^ (C + 1) ∈ Ideal.span {d} := by
  let n := fun j : ℕ ↦ C * (j + 1)
  have hns : StrictMono n := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) hC
  have hn := hns.monotone
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' d
  have := z_ultra p π hπ hc hc' d
  let := normU p hc hc' P π d n hπ
  let := normV p hc hc' P π d n hπ
  let := normE p hc hc' P π d n hπ
  let := normF p hc hc' P π d n hπ
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  let f := a P π d n
  choose y hy hy' using annulus_inverse_bound p hc hc' P π d n hπ
  let b (i : ℕ) := y i * f i x ^ (C + 1)
  have he (i : ℕ) : f i d * b i = f i x ^ (C + 1) := by
    unfold b f
    rw [← mul_assoc, hy, one_mul]
  have ht : Tendsto (fun i ↦ ‖b i‖) atTop (𝓝 0) := by
    have ht' : Tendsto (fun i : ℕ ↦ ((c ^ C)⁻¹ * B ^ (C + 1)) * c ^ i) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul ((c ^ C)⁻¹ * B ^ (C + 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ht'
    rw [← shell_rate hc]
    apply (norm_mul_le (y i) _).trans
    have hp := gauge_pow p π hπ hc hc' _ (annulus_open P π d n i)
    refine (mul_le_mul_of_nonneg_left ((hp (f i x) (Nat.succ_pos C)).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (h i) _)) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_right (hy' i) (pow_nonneg (mul_nonneg hB (pow_nonneg hc.le _)) _)
  refine glue_division (cuts p hc hc' P π d n hπ hn) (sq_nonneg _)
    (detect_norm p hc hc' P π d n hπ hns.tendsto_atTop)
    (fun i t ↦ (res_apply (left P π d n hπ hn i) t).trans
      (res_apply (right P π d n hπ hn i) t).symm)
    d _ (by rw [map_pow, hz, zero_pow (Nat.succ_ne_zero _)]) (annulus_unit P π d n)
      b (fun i ↦ ?_) ht
  rw [map_pow]
  exact he i

/-- In particular the section belongs to the algebraic radical. -/
theorem of_shell_decay : x ∈ (Ideal.span {d}).radical :=
  ⟨C + 1, divides_of_shell_decay p hc hc' P π d hπ x hC hz hB h⟩

end ScottishTwenty.Shell.Regions
end
