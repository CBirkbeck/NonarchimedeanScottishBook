module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radii for the ordinary annulus in Problem 30

Use the base-four Liouville constant, omitting its term at zero. The
index `i : ℕ` corresponds to the truncation at `(i+1)!`. Summability of
the scaled tails controls the total cost of correcting any finite set
of factors, even when the truncation denominators grow very rapidly.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Radii

open Filter Finset LiouvilleNumber
open scoped Nat Topology

/-- Inner logarithmic radius. -/
def a : ℝ := 1

/-- Limiting outer logarithmic radius. -/
def b : ℝ := 2 + ∑' j : ℕ, 1 / (4 : ℝ) ^ (j + 1)!

/-- Rational truncations of the outer radius. -/
def r (i : ℕ) : ℝ := 2 + ∑ j ∈ range (i + 1), 1 / (4 : ℝ) ^ (j + 1)!

/-- Common denominator at the given truncation. -/
def L (i : ℕ) : ℕ := 4 ^ (i + 1)!

/-- Numerator, obtained by putting the terms over the common denominator. -/
def h (i : ℕ) : ℕ := 2 * L i + ∑ j ∈ range (i + 1), 4 ^ ((i + 1)! - (j + 1)!)

theorem L_pos (i : ℕ) : 0 < L i := by unfold L; positivity

theorem r_mul_L (i : ℕ) : r i * L i = (h i : ℝ) := by
  unfold r h L
  push_cast
  rw [add_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [pow_sub₀ _ (by norm_num) (Nat.factorial_le (mem_range.mp hj))]
  ring

theorem r_eq (i : ℕ) : r i = (h i : ℝ) / L i :=
  (eq_div_iff (Nat.cast_ne_zero.mpr (L_pos i).ne')).2 (r_mul_L i)

theorem a_lt_r (i : ℕ) : a < r i :=
  lt_of_lt_of_le (show a < 2 by norm_num [a])
    (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by positivity))

theorem strictMono_r : StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold r
  rw [sum_range_succ _ (i + 1)]
  exact add_lt_add_right (lt_add_of_pos_right _ (by positivity)) _

theorem tendsto_r : Tendsto r atTop (𝓝 b) :=
  tendsto_const_nhds.add
    ((remainder_summable (show (1 : ℝ) < 4 by norm_num) 0).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1))

private theorem b_eq : b = (7 / 4 : ℝ) + liouvilleNumber 4 := by
  rw [liouvilleNumber, (LiouvilleNumber.summable (show (1 : ℝ) < 4 by norm_num)).tsum_eq_zero_add]
  simp only [b, Nat.factorial_zero, pow_one]
  ring

theorem irrational_b : Irrational b := by
  rw [b_eq]
  simpa using (liouville_liouvilleNumber (show 2 ≤ 4 by norm_num)).irrational.ratCast_add (7 / 4)

theorem b_sub_r (i : ℕ) : b - r i = remainder 4 (i + 1) := by
  rw [b_eq, ← partialSum_add_remainder (by norm_num : (1 : ℝ) < 4) (i + 1),
    partialSum, sum_range_succ']
  simp only [r, Nat.factorial_zero, pow_one]
  ring

theorem r_lt_b (i : ℕ) : r i < b :=
  sub_pos.mp (by rw [b_sub_r]; exact remainder_pos (by norm_num) _)

theorem defect_pos (i : ℕ) : 0 < b * L i - h i := by
  rw [← r_mul_L, ← sub_mul]
  exact mul_pos (sub_pos.mpr (r_lt_b i)) (Nat.cast_pos.mpr (L_pos i))

/-- The tail multiplied by its denominator still decays superexponentially. -/
theorem defect_lt (i : ℕ) :
    b * L i - h i < 2 * (1 / (4 : ℝ) ^ ((i + 1) * (i + 1)!)) := by
  rw [← r_mul_L, ← sub_mul, b_sub_r, L, Nat.cast_pow, Nat.cast_ofNat]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (remainder_lt' (i + 1) (show (1 : ℝ) < 4 by norm_num)) (by positivity)) ?_
  rw [Nat.factorial_succ (i + 1), add_mul, one_mul, pow_add]
  field_simp
  norm_num

theorem summable_defect : Summable (fun i ↦ b * L i - h i) := by
  have hs : Summable fun i : ℕ ↦ 1 / (4 : ℝ) ^ ((i + 1) * (i + 1)!) :=
    summable_one_div_pow_of_le (by norm_num) fun i ↦
      (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  exact Summable.of_nonneg_of_le (fun i ↦ (defect_pos i).le) (fun i ↦ (defect_lt i).le)
    (hs.mul_left 2)

/-- Irrational thresholds strictly interleaving the rational truncations. -/
def s (i : ℕ) : ℝ := (exists_irrational_btwn (strictMono_r (Nat.lt_succ_self i))).choose

theorem irrational_s (i : ℕ) : Irrational (s i) :=
  (exists_irrational_btwn (strictMono_r (Nat.lt_succ_self i))).choose_spec.1

theorem r_lt_s (i : ℕ) : r i < s i :=
  (exists_irrational_btwn (strictMono_r (Nat.lt_succ_self i))).choose_spec.2.1

theorem s_lt_r_succ (i : ℕ) : s i < r (i + 1) :=
  (exists_irrational_btwn (strictMono_r (Nat.lt_succ_self i))).choose_spec.2.2

theorem a_lt_s (i : ℕ) : a < s i := (a_lt_r i).trans (r_lt_s i)

theorem s_lt_b (i : ℕ) : s i < b := (s_lt_r_succ i).trans (r_lt_b _)

theorem strictMono_s : StrictMono s :=
  strictMono_nat_of_lt_succ fun i ↦ (s_lt_r_succ i).trans (r_lt_s _)

theorem tendsto_s : Tendsto s atTop (𝓝 b) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_r tendsto_const_nhds
    (fun i ↦ (r_lt_s i).le) (fun i ↦ (s_lt_b i).le)

theorem finite_free {t : ℝ} (ht : t < b) : {i | s i < t}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_s.eventually (eventually_gt_nhds ht))
  exact (Set.finite_Iio N).subset fun i hi ↦ lt_of_not_ge fun h ↦ (hN i h).not_ge (le_of_lt hi)

/-- Away from the thresholds and the limiting endpoint, every derivative
has the same status (free or contractive) throughout a common neighbourhood. -/
theorem locally_constant_free {x : ℝ} (hx : x < b) (hs : ∀ i, x ≠ s i) :
    ∀ᶠ y in 𝓝 x, ∀ i, (s i < x ∧ s i < y) ∨ (x < s i ∧ y < s i) := by
  obtain ⟨u, hxu, hub⟩ := exists_between hx
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | s i < u}, (s i < x ∧ s i < y) ∨ (x < s i ∧ y < s i) := by
    refine (eventually_all_finite (finite_free hub)).2 fun i _ ↦ ?_
    rcases (hs i).lt_or_gt with hi | hi
    · exact (eventually_lt_nhds hi).mono fun _ hy ↦ .inr ⟨hi, hy⟩
    · exact (eventually_gt_nhds hi).mono fun _ hy ↦ .inl ⟨hi, hy⟩
  filter_upwards [h, eventually_lt_nhds hxu] with y hy hyu i
  by_cases hi : s i < u
  · exact hy i hi
  exact .inr ⟨hxu.trans_le (le_of_not_gt hi), hyu.trans_le (le_of_not_gt hi)⟩

/-- Logarithmic Gauss weight of the Laurent monomial `π^d T^m`, indexed by `(d,m)`. -/
def logWeight (x : ℝ) (z : ℤ × ℤ) : ℝ := -(z.1 : ℝ) + x * z.2

theorem logWeight_le_max {l x u : ℝ} (hx : x ∈ Set.Icc l u) (z : ℤ × ℤ) :
    logWeight x z ≤ max (logWeight l z) (logWeight u z) := by
  rcases le_total (z.2 : ℝ) 0 with hm | hm
  · exact le_max_of_le_left (add_le_add_right (mul_le_mul_of_nonpos_right hx.1 hm) _)
  · exact le_max_of_le_right (add_le_add_right (mul_le_mul_of_nonneg_right hx.2 hm) _)

/-- At an irrational radius the logarithmic weight separates Laurent monomials. -/
theorem weight_injective {x : ℝ} (hx : Irrational x) :
    Function.Injective (logWeight x) := by
  rintro ⟨d, m⟩ ⟨e, n⟩ he
  change -(d : ℝ) + x * m = -(e : ℝ) + x * n at he
  have hmn : m = n := by
    by_contra hne
    apply hx.ne_rational (d - e) (m - n)
    refine (eq_div_iff (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne))).mpr ?_
    push_cast
    rw [mul_sub]
    linarith
  subst n
  have : (d : ℝ) = e := by linarith
  exact Prod.ext (Int.cast_injective this) rfl

/-- Choose an integer in a dilated interval with a prescribed margin on both sides.
This also supplies the rescaling used for the stalk witnesses by taking `γ = 1`. -/
theorem scaled_between {x y γ : ℝ} (hxy : x < y) (hγ : 0 ≤ γ) :
    ∃ (H : ℤ) (D : ℕ), 0 < D ∧ x * D + γ < H ∧ (H : ℝ) + γ < y * D := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 * γ + 1) / (y - x))
  have hd : 0 < (D : ℝ) := lt_trans (by positivity) hD
  have h := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hD
  refine ⟨⌊x * D + γ⌋ + 1, D, Nat.cast_pos.mp hd, ?_, ?_⟩
  · push_cast
    exact Int.lt_floor_add_one _
  · push_cast
    linarith [Int.floor_le (x * D + γ)]

/-- With this denominator and exponent the test unit has norm less than one
at the outer endpoint. Every rescaling of the initial variables by a power
of `π` uses a nonnegative exponent, so it preserves boundedness. -/
theorem stalk_scales (i : ℕ) :
    ∃ (H : ℤ) (D : ℕ), 0 < D ∧ (H : ℝ) < b * D ∧ s i * D + 1 < H ∧
      ∀ n : ℕ, 0 ≤ (H - 1) * n - ⌈s i * (n * D : ℕ)⌉ := by
  obtain ⟨H, D, hd, hl, hr⟩ := scaled_between (s_lt_b i) (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨H, D, hd, by linarith, hl, fun n ↦ sub_nonneg.mpr (Int.ceil_le.mpr ?_)⟩
  push_cast
  rw [mul_comm (n : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- Uniform contraction gap and summable logarithmic costs on both sides of a cut.
One may use any real cut below the outer endpoint avoiding the thresholds.
Outside a finite set, the original truncations suffice. -/
theorem cut {t : ℝ} (htb : t < b) (ht : ∀ i, t ≠ s i) :
    ∃ (H : ℕ → ℤ) (D : ℕ → ℕ) (γ : ℝ), 0 < γ ∧ (∀ i, 0 < D i) ∧
      (∀ i, s i < t → s i * D i < H i ∧ γ ≤ t * D i - H i) ∧
      (∀ i, t < s i → (H i : ℝ) < s i * D i ∧ γ ≤ (H i : ℝ) - t * D i) ∧
      Summable (fun i ↦ if s i < t then (H i : ℝ) - a * D i else b * D i - H i) := by
  obtain ⟨u, htu, hub⟩ := exists_between htb
  let γ := u - t
  have hγ : 0 < γ := sub_pos.mpr htu
  have ex (i : ℕ) : ∃ (H : ℤ) (D : ℕ), 0 < D ∧
      (s i < t → s i * D < H ∧ γ ≤ t * D - H) ∧
      (t < s i → (H : ℝ) < s i * D ∧ γ ≤ (H : ℝ) - t * D) ∧
      (u < r i → H = h i ∧ D = L i) := by
    by_cases hi : u < r i
    · have hs := (htu.trans hi).trans (r_lt_s i)
      refine ⟨h i, L i, L_pos i, fun hst ↦ (hs.not_gt hst).elim, fun _ ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
      rw [Int.cast_natCast, ← r_mul_L, ← sub_mul]
      have hp := Nat.cast_pos (α := ℝ) |>.mpr (L_pos i)
      refine ⟨mul_lt_mul_of_pos_right (r_lt_s i) hp, ?_⟩
      exact (sub_le_sub hi.le (le_refl t)).trans
        (le_mul_of_one_le_right (sub_nonneg.mpr (htu.trans hi).le)
          (by exact_mod_cast show 1 ≤ L i from L_pos i))
    rcases (ht i).lt_or_gt with hts | hst
    · obtain ⟨H, D, hd, hl, hr⟩ := scaled_between hts hγ.le
      exact ⟨H, D, hd, fun hst ↦ (hts.not_gt hst).elim, fun _ ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ (hi h).elim⟩
    · obtain ⟨H, D, hd, hl, hr⟩ := scaled_between hst hγ.le
      exact ⟨H, D, hd, fun _ ↦ ⟨by linarith, by linarith⟩, fun hts ↦ (hts.not_gt hst).elim,
        fun h ↦ (hi h).elim⟩
  choose H D hD hleft hright heq using ex
  refine ⟨H, D, γ, hγ, hD, hleft, hright, summable_defect.congr_atTop ?_⟩
  filter_upwards [tendsto_r.eventually (eventually_gt_nhds hub)] with i hi
  have hs := (htu.trans hi).trans (r_lt_s i)
  simp only [ite_eq_right hs.not_gt, (heq i hi).1, (heq i hi).2, Int.cast_natCast]

/-- Uniform leading packet near an irrational radius, including a one-sided endpoint.
Index the nonzero terms of a restricted Laurent series by `ι`. The map `v` remembers
the exponents of `π,T`, forgetting the auxiliary Tate variables. The top packet is
finite and on a neighbourhood the logarithmic gap holds for *all* remaining terms. -/
theorem dominant_packet {ι : Type*} [Nonempty ι] (v : ι → ℤ × ℤ) {l x u : ℝ}
    (hx : x ∈ Set.Icc l u) (hirr : Irrational x)
    (hfin : ∀ c : ℝ, {j | c ≤ max (logWeight l (v j)) (logWeight u (v j))}.Finite) :
    ∃ i, {j | v j = v i}.Finite ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ y in 𝓝[Set.Icc l u] x, ∀ j, v j ≠ v i →
        logWeight y (v j) + δ < logWeight y (v i) := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  let c := logWeight x (v k) - 1
  let S := {j | c ≤ max (logWeight l (v j)) (logWeight u (v j))}
  have hk : c < logWeight x (v k) := sub_lt_self _ one_pos
  have hkS : k ∈ S := hk.le.trans (logWeight_le_max hx _)
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j ↦ logWeight x (v j)) (hfin c) ⟨k, hkS⟩
  refine ⟨i, (hfin c).subset ?_, ?_⟩
  · intro j hj
    change v j = v i at hj
    simp only [Set.mem_ofPred_eq, hj]
    exact hi
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j ∈ S, v j ≠ v i →
      δ < logWeight x (v i) - logWeight x (v j) := by
    refine (eventually_all_finite (hfin c)).2 fun j hj ↦ ?_
    by_cases h : v j = v i
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    have hlt := (hmax j hj).lt_of_ne ((weight_injective hirr).ne h)
    exact ((eventually_lt_nhds (sub_pos.mpr hlt)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h' _ ↦ h'
  have hle : 0 < logWeight x (v i) - c := sub_pos.mpr (hk.trans_le (hmax k hkS))
  obtain ⟨δ, hδpos, hδlt, hgap⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from
    self_mem_nhdsWithin).and
    (((eventually_lt_nhds hle).filter_mono nhdsWithin_le_nhds).and hδ)).exists
  have hc (j : ι) : Continuous (fun y ↦ logWeight y (v j)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have htop : ∀ᶠ y in 𝓝 x, δ < logWeight y (v i) - c :=
    ((hc i).sub continuous_const).continuousAt.eventually (eventually_gt_nhds hδlt)
  have hrest : ∀ᶠ y in 𝓝 x, ∀ j ∈ S, v j ≠ v i →
      δ < logWeight y (v i) - logWeight y (v j) := by
    refine (eventually_all_finite (hfin c)).2 fun j hj ↦ ?_
    by_cases h : v j = v i
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    exact (((hc i).sub (hc j)).continuousAt.eventually
      (eventually_gt_nhds (hgap j hj h))).mono fun _ h' _ ↦ h'
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (htop.and hrest).filter_mono nhdsWithin_le_nhds]
    with y hy h j hji
  by_cases hj : j ∈ S
  · linarith [h.2 j hj hji]
  · have hj' := (logWeight_le_max hy (v j)).trans_lt (lt_of_not_ge hj)
    linarith [h.1]

/-- Only finitely many points in a compact interval admit two different
dominant pairs of Laurent exponents. These are the cuts to avoid in the
dimension-one argument. -/
theorem finite_ties {ι : Type*} [Nonempty ι] (v : ι → ℤ × ℤ) {l u : ℝ}
    (hfin : ∀ c : ℝ, {j | c ≤ max (logWeight l (v j)) (logWeight u (v j))}.Finite) :
    {x ∈ Set.Icc l u | ∃ i j, v i ≠ v j ∧ logWeight x (v i) = logWeight x (v j) ∧
      ∀ k, logWeight x (v k) ≤ logWeight x (v i)}.Finite := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  let c := min (logWeight l (v k)) (logWeight u (v k))
  let cross (p : ι × ι) :=
    ((v p.1).1 - (v p.2).1 : ℝ) / ((v p.1).2 - (v p.2).2 : ℝ)
  refine (((hfin c).prod (hfin c)).image cross).subset ?_
  rintro x ⟨hx, i, j, hne, heq, hmax⟩
  have hk : c ≤ logWeight x (v k) := by
    rcases le_total ((v k).2 : ℝ) 0 with hm | hm
    · exact min_le_of_right_le (add_le_add_right (mul_le_mul_of_nonpos_right hx.2 hm) _)
    · exact min_le_of_left_le (add_le_add_right (mul_le_mul_of_nonneg_right hx.1 hm) _)
  have hi := hk.trans (hmax k)
  refine ⟨(i, j), ⟨hi.trans (logWeight_le_max hx _),
    (hi.trans_eq heq).trans (logWeight_le_max hx _)⟩, ?_⟩
  unfold logWeight at heq
  have hm : ((v i).2 : ℝ) ≠ (v j).2 := by
    intro h
    rw [h] at heq
    exact hne (Prod.ext (Int.cast_injective (α := ℝ) (by linarith)) (Int.cast_injective h))
  apply (div_eq_iff (sub_ne_zero.mpr hm)).mpr
  linarith

/-- At rational endpoints `l = H/D`, `u = J/D`, lift each Laurent monomial
to `π^d T^r U^p V^q` with `U = π^J T^D` and `V = π^(-H) T^(-D)`. The
lifted coefficient weight does not exceed the original annulus weight,
so grouping into the `D` residue classes preserves restrictedness. -/
theorem rational_grouping {l u : ℝ} {H J : ℤ} {D : ℕ}
    (hD : 0 < D) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hH : l * D = (H : ℝ)) (hJ : u * D = (J : ℝ)) (z : ℤ × ℤ) :
    ∃ (r : Fin D) (p q : ℕ) (d : ℤ), (p = 0 ∨ q = 0) ∧
      z.2 = (r.val : ℤ) + D * ((p : ℤ) - q) ∧ z.1 = d + J * p - H * q ∧
      -(d : ℝ) ≤ max (logWeight l z) (logWeight u z) := by
  have hD' : 0 < (D : ℤ) := by exact_mod_cast hD
  have hr := Int.emod_nonneg z.2 hD'.ne'
  have hlt := Int.emod_lt_of_pos z.2 hD'
  let r : Fin D := ⟨(z.2 % D).toNat, by omega⟩
  let k : ℤ := z.2 / D
  let p := k.toNat
  let q := (-k).toNat
  have hpq : p = 0 ∨ q = 0 := by unfold p q; omega
  have hm : z.2 = (r.val : ℤ) + D * ((p : ℤ) - q) := by
    rw [show (p : ℤ) - q = k by unfold p q; omega, show (r.val : ℤ) = z.2 % D by
      change ((z.2 % D).toNat : ℤ) = _; omega]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨r, p, q, z.1 - J * p + H * q, hpq, hm, by ring, ?_⟩
  unfold logWeight
  rw [hm]
  rcases hpq with hp | hq
  · apply le_max_of_le_left
    rw [hp]
    push_cast
    rw [← hH]
    linarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) r.val)]
  · apply le_max_of_le_right
    rw [hq]
    push_cast
    rw [← hJ]
    linarith [mul_nonneg (hl.trans hlu) (Nat.cast_nonneg (α := ℝ) r.val)]

/-- The weight calculation for cofinal rational neighbourhoods. Index all
nonzero Laurent terms of a finite rational datum together, marking the
denominator terms by `D`. If they dominate at `b`, a single denominator
term controls all inequalities on an entire rational tail. Equality is
possible only for the very same pair of exponents. -/
theorem controlling_denominator {ι : Type*} [Nonempty ι] (v : ι → ℤ × ℤ)
    (D : Set ι) {l : ℝ} (hl : l < b)
    (hfin : ∀ c : ℝ, {j | c ≤ max (logWeight l (v j)) (logWeight b (v j))}.Finite)
    (h : ∀ j, ∃ k ∈ D, logWeight b (v j) ≤ logWeight b (v k)) :
    ∃ i ∈ D, ∃ t : ℚ, l < t ∧ (t : ℝ) < b ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (t : ℝ) b, ∀ j, v j = v i ∨
        logWeight y (v j) + δ < logWeight y (v i) := by
  have hb : b ∈ Set.Icc l b := ⟨hl.le, le_rfl⟩
  obtain ⟨i, _, δ, hδ, hg⟩ := dominant_packet v hb irrational_b hfin
  obtain ⟨k, hk, hik⟩ := h i
  have he : v k = v i := by
    by_contra hne
    linarith [hg.self_of_nhdsWithin hb k hne]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hg
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (max_lt hl (sub_lt_self _ hε))
  obtain ⟨hlt, hbt⟩ := max_lt_iff.mp ht
  refine ⟨k, hk, t, hlt, ht', δ, hδ, ?_⟩
  intro y hy j
  rw [he]
  by_cases hj : v j = v i
  · exact .inl hj
  have hby : y ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  exact .inr (hball ⟨hby, hlt.le.trans hy.1, hy.2⟩ j hj)

end ScottishThirty.Radii
end
