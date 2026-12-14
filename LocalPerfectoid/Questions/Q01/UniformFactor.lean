module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rational factors controlled by a common lower bound
-/

public section

namespace ScottishBookUniform


variable {A : Type*} {ι : Type*} [Field A]

private theorem choose_scale (π : A) (v : ι → MulRingSeminorm A) (hπ : ∀ i, v i π = 2)
    {s : ℝ} (hs : 0 < s) : ∃ c : A, ∀ i, 2 * s ≤ v i c ∧ v i c ≤ 4 * s := by
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow (show 0 < 2 * s by positivity) (show (1:ℝ) < 2 by norm_num)
  refine ⟨π ^ (j+1), fun i => ?_⟩
  rw [map_zpow₀, hπ]
  refine ⟨hj'.le, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
  linarith

private theorem perturbation (w : MulRingSeminorm A) {m : ℝ} (hm : 0 < m) (f : A)
    (hl : m ≤ w f) (k : ℕ) (hk : k ≠ 0) (c : A)
    (hc : 2 * m ^ k ≤ w c ∧ w c ≤ 4 * m ^ k) :
    let d := c * f / f ^ k
    let r := (w f / m) ^ k
    (2 * w f ≤ w d * r ∧ w d * r ≤ 4 * w f) ∧ w d ≤ 4 * m := by
  have hpos := hm.trans_le hl
  let d := c * f / f ^ k
  let r := (w f / m) ^ k
  have he : w d * r = w c * w f / m ^ k := by
    unfold d r
    rw [map_div₀, map_mul, map_pow, div_pow]
    field_simp
  have hbd : 2 * w f ≤ w d * r ∧ w d * r ≤ 4 * w f := by
    rw [he, le_div_iff₀ (pow_pos hm k), div_le_iff₀ (pow_pos hm k)]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hc.1 hpos.le]
    · linarith only [mul_le_mul_of_nonneg_right hc.2 hpos.le]
  have hle : w f / m ≤ r := le_self_pow₀ ((one_le_div hm).mpr hl) hk
  refine ⟨hbd, le_of_mul_le_mul_right ?_ (show 0 < r from (one_pos.trans_le
    (((one_le_div hm).mpr hl).trans hle)))⟩
  refine hbd.2.trans ?_
  have : w f ≤ r * m := (div_le_iff₀ hm).mp hle
  linarith only [this]

/-- The rational factor absorbs a uniform amount near the lower level and
approaches one rapidly away from that level. -/
theorem factors (v : ι → MulRingSeminorm A) (hna : ∀ i, IsNonarchimedean (v i))
    (π : A) (hπ : ∀ i, v i π = 2) (f : A) (m : ℝ) (hm : 0 < m)
    (hl : ∀ k, m ≤ v k f)
    (hg : ∀ g : A, (∀ k, v k (g - f) ≤ 4 * m) → ∀ k, m / 2 ≤ v k g) (n : ℕ) :
    ∃ x : A, ∀ i, v i x ≤ 8 ∧ v i (x-1) ≤ 8 ∧
      ((v i f / m) ^ (4^n) ≤ 3/2 → v i x ≤ 3/4) ∧
      (4 < (v i f / m) ^ (4^n) → v i x = 1 ∧ v i (x-1) ≤ 4 / ((v i f / m) ^ (4^n))) := by
  let k : ℕ := 4 ^ n
  have hk : k ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨c, hc⟩ := choose_scale π v hπ (pow_pos hm k)
  let d := c * f / f ^ k
  let g := f - d
  have hsmall (i : ι) : v i d ≤ 4 * m :=
    (perturbation (v i) hm f (hl i) k hk c (hc i)).2
  have hg' : ∀ i, m / 2 ≤ v i g := hg g (fun i => by
    rw [show g - f = -d by unfold g; ring, map_neg_eq_map]
    exact hsmall i)
  refine ⟨f / g, fun i => ?_⟩
  let w := v i
  let r := (w f / m) ^ k
  have hf : 0 < w f := hm.trans_le (hl i)
  have hgp : 0 < w g := (half_pos hm).trans_le (hg' i)
  have hne : g ≠ 0 := fun he => hgp.ne' (he ▸ map_zero w)
  have hbd : 2 * w f ≤ w d * r ∧ w d * r ≤ 4 * w f :=
    (perturbation w hm f (hl i) k hk c (hc i)).1
  rw [div_sub_one hne, show f - g = d by unfold g; ring, map_div₀, map_div₀]
  change w f / w g ≤ 8 ∧ w d / w g ≤ 8 ∧
    (r ≤ 3/2 → w f / w g ≤ 3/4) ∧ (4 < r → w f / w g = 1 ∧ w d / w g ≤ 4 / r)
  have hd8 : w d / w g ≤ 8 :=
    (div_le_iff₀ hgp).mpr (by linarith only [(show w d ≤ 4 * m from hsmall i),
      (show m / 2 ≤ w g from hg' i)])
  have hdpos : 0 ≤ w d := apply_nonneg w d
  by_cases hr : 4 < r
  · have hdf : w d < w f := by
      by_contra! h
      linarith only [hbd.2, mul_lt_mul_of_pos_left hr (hf.trans_le h), h]
    have he : w g = w f := by
      unfold g
      rw [sub_eq_add_neg]
      exact (hna i).add_eq_left_of_lt (map_neg_eq_map w) (by rwa [map_neg_eq_map])
    rw [he] at hd8 ⊢
    rw [div_self hf.ne']
    exact ⟨by norm_num, hd8, fun h => by linarith, fun _ =>
      ⟨rfl, (div_le_div_iff₀ hf (by linarith : 0 < r)).mpr hbd.2⟩⟩
  · have hr' : w f / m ≤ r := le_self_pow₀ ((one_le_div hm).mpr (hl i)) hk
    have hf4 := (div_le_iff₀ hm).mp (hr'.trans (not_lt.mp hr))
    refine ⟨(div_le_iff₀ hgp).mpr (by linarith only [hf4, (show m / 2 ≤ w g from hg' i)]),
      hd8, ?_, fun h => (hr h).elim⟩
    intro h
    have hdf : w f < w d := by
      linarith only [hbd.1, mul_le_mul_of_nonneg_left h hdpos, hf]
    have he : w g = w d := by
      unfold g
      rw [sub_eq_add_neg, (hna i).add_eq_right_of_lt (map_neg_eq_map w)
        (show w f < w (-d) by rwa [map_neg_eq_map]), map_neg_eq_map]
    rw [div_le_iff₀ hgp, he]
    linarith only [hbd.1, mul_le_mul_of_nonneg_left h hdpos]

end ScottishBookUniform
