module

public import LocalPerfectoid.Questions.Q33.Complete
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The spectral norm of the principal filtration

On a perfect ring of characteristic `p`, the bound of radius `exp(-m/p^n)`
is tested by divisibility of the `p^n`-th power by `x^m`. This avoids
inverting `x`, which can be a zero divisor. A strict norm inequality
implies the corresponding divisibility. Equality is deliberately allowed
only in the reverse direction.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyThree.Weight

variable (p : ℕ) {S : Type*} [CommRing S] (x : S)

/-- Radius corresponding to `m / p^n`. -/
def rad (m n : ℕ) : ℝ := Real.exp (-(m : ℝ) / p ^ n)

/-- Allowed upper bounds for the norm. -/
def bounds (a : S) : Set ℝ :=
  {r | ∃ m n : ℕ, x ^ m ∣ a ^ (p ^ n) ∧ r = rad p m n}

/-- Spectral norm attached to the `x`-adic filtration. -/
def norm (a : S) := sInf (bounds p x a)

theorem bounds_one (a : S) : 1 ∈ bounds p x a :=
  ⟨0, 0, by simp, by simp [rad]⟩

theorem bounds_nonneg (a : S) : 0 ∈ lowerBounds (bounds p x a) := by
  rintro _ ⟨m, n, _, rfl⟩
  exact (Real.exp_pos _).le

theorem nonneg (a : S) : 0 ≤ norm p x a :=
  le_csInf ⟨_, bounds_one p x a⟩ (bounds_nonneg p x a)

theorem le_one (a : S) : norm p x a ≤ 1 :=
  csInf_le ⟨_, bounds_nonneg p x a⟩ (bounds_one p x a)

variable {x} in
theorem le_rad {a : S} {m n : ℕ} (h : x ^ m ∣ a ^ (p ^ n)) :
    norm p x a ≤ rad p m n :=
  csInf_le ⟨_, bounds_nonneg p x a⟩ ⟨m, n, h, rfl⟩

variable {x} in
theorem le_exp {a : S} {m : ℕ} (h : x ^ m ∣ a) :
    norm p x a ≤ Real.exp (-(m : ℝ)) := by
  simpa [rad] using le_rad (x := x) p (a := a) (m := m) (n := 0) (by simpa)

theorem zero : norm p x 0 = 0 := by
  refine le_antisymm ?_ (nonneg p x _)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (fun n ↦ le_exp p (m := n) (dvd_zero _))

theorem induction {a : S} {P : ℝ → Prop} (hc : IsClosed {r | P r})
    (h : ∀ m n : ℕ, x ^ m ∣ a ^ (p ^ n) → P (rad p m n)) : P (norm p x a) := by
  refine closure_minimal (s := bounds p x a) ?_ hc
    (csInf_mem_closure ⟨_, bounds_one p x a⟩ ⟨_, bounds_nonneg p x a⟩)
  rintro _ ⟨m, n, hd, rfl⟩
  exact h m n hd

variable [hp : Fact p.Prime]
include hp

theorem rad_shift (m n k : ℕ) : rad p (m * p ^ k) (n + k) = rad p m n := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  simp only [rad, Nat.cast_mul, Nat.cast_pow, pow_add]
  congr 1
  field_simp

theorem common {a b : S} {P : ℝ → ℝ → Prop} (hc : ∀ r, IsClosed {s | P r s})
    (hd : ∀ s, IsClosed {r | P r s})
    (h : ∀ m k n : ℕ, x ^ m ∣ a ^ (p ^ n) → x ^ k ∣ b ^ (p ^ n) →
      P (rad p m n) (rad p k n)) : P (norm p x a) (norm p x b) := by
  refine induction p x (P := fun r ↦ P r (norm p x b)) (hd _) fun m n ha ↦ induction p x
    (hc _) fun k l hb ↦ ?_
  have ha' : x ^ (m * p ^ l) ∣ a ^ (p ^ (n + l)) := by
    rw [pow_mul, pow_add, pow_mul]; exact pow_dvd_pow_of_dvd ha _
  have hb' : x ^ (k * p ^ n) ∣ b ^ (p ^ (n + l)) := by
    rw [add_comm n l, pow_mul, pow_add, pow_mul]; exact pow_dvd_pow_of_dvd hb _
  have H := h _ _ _ ha' hb'
  rwa [rad_shift, add_comm n l, rad_shift] at H

theorem mul (a b : S) : norm p x (a * b) ≤ norm p x a * norm p x b := by
  refine common p x (P := fun r s ↦ norm p x (a * b) ≤ r * s)
    (fun _ ↦ isClosed_le continuous_const (by fun_prop))
    (fun _ ↦ isClosed_le continuous_const (by fun_prop)) ?_
  intro m k n ha hb
  have he : rad p m n * rad p k n = rad p (m + k) n := by
    simp only [rad, ← Real.exp_add, Nat.cast_add, neg_add, add_div]
  rw [he]
  apply le_rad
  rw [pow_add, mul_pow]
  exact mul_dvd_mul ha hb

theorem prime_pow (a : S) : norm p x (a ^ p) = norm p x a ^ p := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  apply le_antisymm
  · refine induction p x (P := fun r ↦ norm p x (a ^ p) ≤ r ^ p)
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro m n ha
    rw [show rad p m n ^ p = rad p (m * p) n by
      rw [rad, ← Real.exp_natCast_mul, rad, Nat.cast_mul]; congr 1; ring]
    apply le_rad
    rw [pow_mul, ← pow_mul a, mul_comm p, pow_mul]
    exact pow_dvd_pow_of_dvd ha _
  · refine induction p x (P := fun r ↦ norm p x a ^ p ≤ r)
      (isClosed_le continuous_const continuous_id) ?_
    intro m n ha
    have h : norm p x a ≤ rad p m (n + 1) := by
      apply le_rad
      rwa [pow_succ', pow_mul]
    rw [← show rad p m (n + 1) ^ p = rad p m n by
      rw [rad, ← Real.exp_natCast_mul, rad, pow_succ]; congr 1; field_simp]
    exact pow_le_pow_left₀ (nonneg p x _) h _

variable [CharP S p]

theorem add (a b : S) : norm p x (a + b) ≤ max (norm p x a) (norm p x b) := by
  refine common p x (P := fun r s ↦ norm p x (a + b) ≤ max r s)
    (fun _ ↦ isClosed_le continuous_const (by fun_prop))
    (fun _ ↦ isClosed_le continuous_const (by fun_prop)) ?_
  intro m k n ha hb
  rcases le_total m k with h | h
  · refine le_max_of_le_left (le_rad p ?_)
    rw [add_pow_char_pow]
    exact dvd_add ha ((pow_dvd_pow x h).trans hb)
  · refine le_max_of_le_right (le_rad p ?_)
    rw [add_pow_char_pow]
    exact dvd_add ((pow_dvd_pow x h).trans ha) hb

omit [CharP S p] in
theorem neg (a : S) : norm p x (-a) = norm p x a := by
  have aux (b : S) : norm p x (-b) ≤ norm p x b := by
    rw [← neg_one_mul]
    exact (mul p x _ _).trans (mul_le_of_le_one_left (nonneg p x _) (le_one p x _))
  exact le_antisymm (aux _) (by simpa using aux (-a))

variable [PerfectRing S p]

private theorem dvd_of_le {a : S} {m n i j : ℕ} (hd : x ^ i ∣ a ^ (p ^ j))
    (he : rad p i j ≤ rad p m n) :
    x ^ m ∣ a ^ (p ^ n) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hle : m * p ^ j ≤ i * p ^ n := by
    rw [rad, rad, Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity),
      neg_mul, neg_mul, neg_le_neg_iff] at he
    exact_mod_cast he
  have hpow : (x ^ m) ^ (p ^ j) ∣ (a ^ (p ^ n)) ^ (p ^ j) := by
    rw [← pow_mul, ← pow_mul, mul_comm (p ^ n), pow_mul a]
    exact (pow_dvd_pow x hle).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _)
  let e := iterateFrobeniusEquiv S p j
  have heq : e (x ^ m) ∣ e (a ^ (p ^ n)) := hpow
  simpa using map_dvd e.symm heq

/-- A strict bound gives divisibility, including when `x` is a zero divisor. -/
theorem dvd_of_lt {a : S} {m n : ℕ} (h : norm p x a < rad p m n) :
    x ^ m ∣ a ^ (p ^ n) := by
  obtain ⟨_, ⟨i, j, hd, rfl⟩, he⟩ :=
    exists_lt_of_csInf_lt (s := bounds p x a) ⟨_, bounds_one p x a⟩ h
  exact dvd_of_le p x hd he.le

/-- A finite family with norms strictly below `r` has a single common
divisor with norm strictly below `r`. No assumption on `S` being a domain. -/
theorem divisor {ι : Type*} [Fintype ι] (a : ι → S) {r : ℝ} (hr : 0 < r)
    (ha : ∀ i, norm p x (a i) < r) :
    ∃ c : S, norm p x c < r ∧ ∀ i, c ∣ a i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by rwa [zero], isEmptyElim⟩
  | inr h =>
    have hrad (i : ι) : ∃ m n : ℕ, x ^ m ∣ a i ^ (p ^ n) ∧ rad p m n < r := by
      obtain ⟨_, ⟨k, l, hd, rfl⟩, he⟩ :=
        exists_lt_of_csInf_lt (s := bounds p x (a i)) ⟨_, bounds_one p x (a i)⟩ (ha i)
      exact ⟨_, _, hd, he⟩
    choose m n hd he using hrad
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ rad p (m i) (n i)) Finset.univ_nonempty
    let e := iterateFrobeniusEquiv S p (n k)
    let c := e.symm (x ^ m k)
    have hc : c ^ (p ^ n k) = x ^ m k := e.apply_symm_apply _
    refine ⟨c, lt_of_le_of_lt (le_rad p (by rw [hc])) (he k), fun i ↦ ?_⟩
    have hdiv : x ^ m k ∣ e (a i) := dvd_of_le p x (hd i) (hk i (Finset.mem_univ _))
    simpa [c] using map_dvd e.symm hdiv

theorem dvd_of_lt_exp {a : S} {m : ℕ} (h : norm p x a < Real.exp (-(m : ℝ))) :
    x ^ m ∣ a := by
  simpa using dvd_of_lt p x (a := a) (m := m) (n := 0) (by simpa [rad])

theorem eq_zero [IsHausdorff (Ideal.span {x}) S] {a : S} (h : norm p x a = 0) : a = 0 := by
  refine IsHausdorff.haus' (I := Ideal.span {x}) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  apply dvd_of_lt_exp p x
  rw [h]
  exact Real.exp_pos _

/-- The spectral norm. -/
def ringNorm [IsHausdorff (Ideal.span {x}) S] : RingNorm S where
  toFun := norm p x
  map_zero' := zero p x
  add_le' a b := (add p x a b).trans (max_le
    (le_add_of_nonneg_right (nonneg p x _)) (le_add_of_nonneg_left (nonneg p x _)))
  neg' := neg p x
  mul_le' := mul p x
  eq_zero_of_map_eq_zero' _ := eq_zero p x

end ScottishThirtyThree.Weight
end
