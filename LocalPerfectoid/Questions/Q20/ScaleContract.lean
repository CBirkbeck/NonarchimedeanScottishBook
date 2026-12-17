module
public import LocalPerfectoid.Questions.Q20.BoundaryMap

/-! # Normalized power-multiplicative norms and common units -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Scale
open TauCeti TauCeti.Huber Filter Topology

variable {A B : Type} [NormedCommRing A] [NormedCommRing B] {c : ℝ}
    (u : Scale A c) (v : Scale B c)
    (hc : 0 < c) (hc' : c < 1)
    (ha : IsPowMul (‖·‖ : A → ℝ)) (hb : IsPowMul (‖·‖ : B → ℝ))

include ha in
theorem norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  have e : ‖(1 : A) ^ 2‖ = ‖(1 : A)‖ ^ 2 := ha _ (by decide)
  rw [one_pow] at e
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h (zero_lt_one.trans h)
  rw [mul_one, ← pow_two] at hh
  exact hh.ne e

include ha in
theorem zpow_le (n : ℤ) : ‖(↑(u.u ^ n) : A)‖ ≤ c ^ n := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    cases n with
    | zero => simpa using norm_one_le ha
    | succ n =>
      exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) u.small _)
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) u.large _)

include hc ha in
theorem scale_mul (n : ℤ) (x : A) : ‖(↑(u.u ^ n) : A) * x‖ = c ^ n * ‖x‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (u.zpow_le ha n) (norm_nonneg _))) ?_
  have h := (norm_mul_le (↑(u.u ^ (-n)) : A) (↑(u.u ^ n) * x)).trans
    (mul_le_mul_of_nonneg_right (u.zpow_le ha (-n)) (norm_nonneg _))
  rw [zpow_neg, zpow_neg, Units.inv_mul_cancel_left] at h
  exact (le_inv_mul_iff₀ (zpow_pos hc n)).mp h

include hc hc' ha hb in
/-- Comparing just positively powered elements after rescaling by integer
powers of the unit detects the exact ordering of the two norms. -/
theorem compare (x : A) (y : B)
    (h : ∀ (n : ℤ) (m : ℕ), 0 < m →
      ‖(↑(u.u ^ n) : A) * x ^ m‖ < 1 → ‖(↑(v.u ^ n) : B) * y ^ m‖ ≤ 1) :
    ‖y‖ ≤ ‖x‖ := by
  by_contra! hxy
  obtain ⟨t, htx, hty⟩ := exists_between hxy
  have ht := (norm_nonneg x).trans_lt htx
  have hci := (one_lt_inv₀ hc).mpr hc'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c⁻¹ ((one_lt_div ht).mpr hty)
  have hmp : 0 < m := Nat.pos_of_ne_zero fun e ↦ by
    rw [e, pow_zero] at hm
    exact hci.not_ge hm.le
  rw [div_pow, lt_div_iff₀ (pow_pos ht m)] at hm
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (pow_pos ht m) hci
  have h₁ : ‖(↑(u.u ^ (n + 1)) : A) * x ^ m‖ < 1 := by
    rw [scale_mul u hc ha, show ‖x ^ m‖ = ‖x‖ ^ m from ha _ hmp]
    rw [inv_zpow] at hn'
    rw [← lt_inv_mul_iff₀ (zpow_pos hc (n + 1)), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) htx.le m).trans_lt hn'
  have h₂ := h (n + 1) m hmp h₁
  rw [scale_mul v hc hb, show ‖y ^ m‖ = ‖y‖ ^ m from hb _ hmp] at h₂
  have h₃ : ‖y‖ ^ m ≤ c⁻¹ ^ (n + 1) := by
    rw [inv_zpow]
    exact (le_inv_mul_iff₀ (zpow_pos hc (n + 1))).mpr h₂ |>.trans (mul_one _).le
  rw [zpow_add₀ (inv_ne_zero hc.ne'), zpow_one, mul_comm] at h₃
  exact hm.not_ge (h₃.trans (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hc.le)))

variable (f : A →+* B) (he : f (u.u : A) = (v.u : B))

include he in
theorem zpow_map (n : ℤ) : f (↑(u.u ^ n) : A) = (↑(v.u ^ n) : B) := by
  have h : Units.map f.toMonoidHom u.u = v.u := Units.ext he
  change (↑(Units.map f.toMonoidHom (u.u ^ n)) : B) = _
  rw [map_zpow, h]

include he hc hc' ha hb

/-- Continuous restrictions preserving the same scale are contractions. -/
theorem contract (hf : Continuous f) (x : A) : ‖f x‖ ≤ ‖x‖ := by
  refine compare u v hc hc' ha hb x (f x) fun n m _ hx ↦ ?_
  rw [← zpow_map u v f he, ← map_pow, ← map_mul]
  exact ((v.pseudo hc').isPowerBounded_iff_norm_le_one hb).mp
    (IsPowerBounded.map_of_isPseudoUniformizer (u.pseudo hc') hf.continuousAt
      (IsPowerBounded.of_norm_le_one hx.le))

theorem inverse (hf : ∀ x, IsPowerBounded (f x) → IsPowerBounded x)
    (x : A) : ‖x‖ ≤ ‖f x‖ := by
  refine compare v u hc hc' hb ha (f x) x fun n m _ hx ↦ ?_
  rw [← zpow_map u v f he, ← map_pow, ← map_mul] at hx
  exact ((u.pseudo hc').isPowerBounded_iff_norm_le_one ha).mp
    (hf _ (IsPowerBounded.of_norm_le_one hx.le))

theorem isometry (hf : IsInducing f) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  refine le_antisymm (u.contract v hc hc' ha hb f he hf.continuous _) ?_
  refine compare v u hc hc' hb ha _ _ fun n m _ hx ↦ ?_
  rw [← zpow_map u v f he, ← map_pow, ← map_mul] at hx
  have aux (z : A) (hz : ‖f z‖ < 1) : ‖z‖ ≤ 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) := by
      rw [hf.tendsto_nhds_iff, map_zero]
      simpa only [Function.comp_def, map_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
    obtain ⟨k, hk, hk'⟩ := ((hlim.eventually (Metric.ball_mem_nhds _ one_pos)).and
      (eventually_gt_atTop 0)).exists
    have hk'' : ‖z ^ k‖ < 1 := mem_ball_zero_iff.mp hk
    rw [show ‖z ^ k‖ = ‖z‖ ^ k from ha _ hk'] at hk''
    exact le_of_not_gt fun h ↦ hk''.not_ge (one_le_pow₀ h.le)
  exact aux _ hx

end ScottishTwenty.Shell.Scale
end
