module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cyclotomic distance sums for the Fourier construction -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial Real IsUltrametricDist
open scoped Classical

def v {K : Type*} [NormedField K] (p : ℕ) (x : K) := Real.logb ‖(p : K)‖ ‖x‖
def High {K : Type*} [NormedField K] (p : ℕ) (x : K) (b : ℝ) := x = 0 ∨ b ≤ v p x
def c (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
def a (p n : ℕ) : ℝ := c p * (p : ℝ) / (p : ℝ) ^ n
def H (K : Type*) [Field K] (p n : ℕ) := nthRootsFinset (p ^ n) (1 : K)
def D (K : Type*) [Field K] (p n : ℕ) := H K p n \ H K p (n - 1)

variable {K : Type*} [NormedField K] {p : ℕ} {x y : K} {b d : ℝ} {r s : ℕ}

@[simp] lemma v_zero : v p (0 : K) = 0 := by simp [v]
@[simp] lemma v_one : v p (1 : K) = 0 := by simp [v]
lemma v_mul (hx : x ≠ 0) (hy : y ≠ 0) : v p (x * y) = v p x + v p y := by
  rw [v, norm_mul, logb_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  rfl
lemma v_div (hx : x ≠ 0) (hy : y ≠ 0) : v p (x / y) = v p x - v p y := by
  rw [v, norm_div, logb_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  rfl
lemma v_prod {ι : Type*} (S : Finset ι) (f : ι → K) (h : ∀ i ∈ S, f i ≠ 0) :
    v p (∏ i ∈ S, f i) = ∑ i ∈ S, v p (f i) := by
  rw [v, norm_prod, logb_prod _ _ (fun i hi ↦ norm_ne_zero_iff.mpr (h i hi))]
  rfl
lemma v_pow (n : ℕ) : v p (x ^ n) = n * v p x := by rw [v, norm_pow, logb_pow]; rfl
lemma v_sub_comm : v p (x - y) = v p (y - x) := by rw [v, v, norm_sub_rev]
lemma High.mono (h : High p x b) (hd : d ≤ b) : High p x d :=
  h.imp_right (hd.trans ·)
lemma High.mul (h : High p x b) (h' : High p y d) : High p (x * y) (b + d) := by
  by_cases hx : x = 0
  · exact .inl (by rw [hx, zero_mul])
  by_cases hy : y = 0
  · exact .inl (by rw [hy, mul_zero])
  exact .inr (by rw [v_mul hx hy]; exact add_le_add (h.resolve_left hx) (h'.resolve_left hy))
lemma High.neg (h : High p x b) : High p (-x) b := by simpa [High, v] using h

variable [Fact p.Prime]
lemma ppos : 0 < p := (Fact.out : p.Prime).pos
lemma pgt : 1 < p := (Fact.out : p.Prime).one_lt
lemma preal : 1 < (p : ℝ) := by exact_mod_cast (pgt (p := p))
lemma cpos : 0 < c p := one_div_pos.mpr (sub_pos.mpr preal)
lemma apos : 0 < a p r := by have := cpos (p := p); have := ppos (p := p); unfold a; positivity
lemma a_decr (h : r < s) : a p s < a p r := by
  have := cpos (p := p)
  have := ppos (p := p)
  unfold a
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (pow_lt_pow_right₀ preal h)

lemma mem_H : x ∈ H K p r ↔ x ^ (p ^ r) = 1 :=
  mem_nthRootsFinset (pow_pos ppos _) _
lemma H_mono (h : r ≤ s) : H K p r ⊆ H K p s := by
  intro z hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mem_H, pow_add, pow_mul, mem_H.mp hz, one_pow]
lemma H_one : (1 : K) ∈ H K p r := mem_H.mpr (one_pow _)
lemma H_norm (hx : x ∈ H K p r) : ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg x) zero_le_one (pow_pos (ppos (p := p)) r).ne').mp
  rw [← norm_pow, mem_H.mp hx, one_pow, norm_one]
lemma H_ne (hx : x ∈ H K p r) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [H_norm hx]; exact one_ne_zero)
lemma H_v (hx : x ∈ H K p r) : v p x = 0 := by rw [v, H_norm hx, logb_one]
omit [Fact p.Prime] in
lemma D_H (hx : x ∈ D K p r) : x ∈ H K p r := (mem_sdiff.mp hx).1
lemma D_ne (hx : x ∈ D K p r) : x ≠ 1 := fun h ↦
  (mem_sdiff.mp hx).2 (h.symm ▸ H_one)
lemma D_prim (hx : x ∈ D K p r) : IsPrimitiveRoot x (p ^ r) := by
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one (mem_H.mp (D_H hx)))
  rcases hi.eq_or_lt with h | h
  · exact IsPrimitiveRoot.iff_orderOf.mpr (h ▸ he)
  exact False.elim ((mem_sdiff.mp hx).2 (H_mono (show i ≤ r - 1 by omega)
    (mem_H.mpr (he ▸ pow_orderOf_eq_one x))))

variable [CharZero K] (hp : ‖(p : K)‖ < 1)
include hp

omit hp in
lemma norm_p_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ppos.ne')

lemma v_p : v p (p : K) = 1 := by
  have h : 0 < ‖(p : K)‖ := norm_p_pos
  exact div_self (Real.log_neg h hp).ne

lemma v_anti (hx : x ≠ 0) (h : ‖x‖ ≤ ‖y‖) : v p y ≤ v p x :=
  (Real.strictAntiOn_logb_of_base_lt_one norm_p_pos hp).antitoneOn
    (norm_pos_iff.mpr hx) ((norm_pos_iff.mpr hx).trans_le h) h
lemma v_lt_norm (hx : x ≠ 0) (h : v p x < v p y) : ‖y‖ < ‖x‖ :=
  lt_of_not_ge fun h' ↦ h.not_ge (v_anti hp hx h')

variable [IsUltrametricDist K]
lemma High.add (h : High p x b) (h' : High p y b) : High p (x + y) b := by
  by_cases hxy : x + y = 0
  · exact .inl hxy
  right
  have hnorm := norm_add_le_max x y
  rcases le_max_iff.mp hnorm with hx | hy
  · exact le_trans (h.resolve_left (norm_pos_iff.mp ((norm_pos_iff.mpr hxy).trans_le hx)))
      (v_anti hp hxy hx)
  · exact le_trans (h'.resolve_left (norm_pos_iff.mp ((norm_pos_iff.mpr hxy).trans_le hy)))
      (v_anti hp hxy hy)
lemma High.sum {ι : Type*} (S : Finset ι) (f : ι → K)
    (h : ∀ i ∈ S, High p (f i) b) : High p (∑ i ∈ S, f i) b := by
  induction S using Finset.induction_on with
  | empty => exact .inl (by simp)
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add hp (ih fun k hk ↦ h k (mem_insert_of_mem hk))
lemma v_sub (hx : x ≠ 0) (h : v p x < v p y) : v p (x - y) = v p x := by
  have hz := v_lt_norm hp hx h
  have ht := norm_add_le_max x (-y)
  rw [norm_neg, max_eq_left hz.le, ← sub_eq_add_neg] at ht
  have h' := norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h'
  have hu : ‖x - y‖ = ‖x‖ := le_antisymm ht ((le_max_iff.mp h').resolve_right hz.not_ge)
  rw [v, hu]; rfl

omit hp [CharZero K] in
lemma D_norm_same (hx : x ∈ D K p r) (hy : y ∈ D K p r) :
    ‖1 - x‖ = ‖1 - y‖ := by
  suffices ∀ z w : K, z ∈ D K p r → w ∈ D K p r → ‖1 - z‖ ≤ ‖1 - w‖ from
    le_antisymm (this x y hx hy) (this y x hy hx)
  intro z w hz hw
  obtain ⟨i, _, hi⟩ := (D_prim hw).eq_pow_of_pow_eq_one (mem_H.mp (D_H hz))
  have h (j : ℕ) : ‖1 - w ^ j‖ ≤ ‖1 - w‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (1 : K) - w ^ (j + 1) = 1 - w + w * (1 - w ^ j) by ring]
      refine (norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rwa [norm_mul, H_norm (D_H hw), one_mul]
  exact hi ▸ h i

variable (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
include hζ
omit hp [Fact p.Prime] [CharZero K] [IsUltrametricDist K] in
lemma card_H (s : ℕ) : #(H K p s) = p ^ s := (hζ s).choose_spec.card_nthRootsFinset

omit [IsUltrametricDist K] in
lemma sum_H (hx : x ∈ H K p r) : ∑ y ∈ H K p r, v p (x - y) = r := by
  have h := Polynomial.X_pow_sub_one_eq_prod (pow_pos ppos r) (hζ r).choose_spec
  change X ^ (p ^ r) - (1 : K[X]) = ∏ y ∈ H K p r, (X - C y) at h
  rw [← mul_prod_erase _ _ hx] at h
  have h' := congrArg (fun f ↦ eval x (derivative f)) h
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
    derivative_X, derivative_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, eval_pow, eval_prod, Nat.cast_pow] at h'
  rw [← add_sum_erase _ _ hx, sub_self, v_zero, zero_add,
    ← v_prod _ _ (fun y hy ↦ sub_ne_zero.mpr (mem_erase.mp hy).1.symm), ← h',
    v_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr ppos.ne')) (pow_ne_zero _ (H_ne hx)), v_pow, v_p hp,
    v_pow, H_v hx]
  ring

omit hp [CharZero K] [IsUltrametricDist K] in
lemma card_D (hr : 0 < r) : (#(D K p r) : ℝ) = (p : ℝ) ^ (r - 1) * ((p : ℝ) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [D, Nat.succ_sub_one, card_sdiff_of_subset (H_mono (Nat.le_succ r)), card_H hζ, card_H hζ,
    Nat.cast_sub (Nat.pow_le_pow_right ppos (Nat.le_succ r)), Nat.cast_pow, Nat.cast_pow, pow_succ]
  ring

lemma v_D (hx : x ∈ D K p r) : v p (1 - x) = a p r := by
  cases r with
  | zero => exact False.elim ((mem_sdiff.mp hx).2 (D_H hx))
  | succ r =>
    have h := sum_sdiff (H_mono (K := K) (p := p) (Nat.le_succ r)) (f := fun y ↦ v p (1 - y))
    rw [sum_H hp hζ H_one, sum_H hp hζ H_one,
        sum_congr rfl (g := fun _ ↦ v p (1 - x)) (fun y hy ↦ by rw [v, v, D_norm_same hy hx]),
        sum_const, nsmul_eq_mul, Nat.cast_succ] at h
    have he := card_D hζ (Nat.succ_pos r)
    rw [D, Nat.succ_sub_one] at he
    rw [he] at h
    have hp1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr preal).ne'
    have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
    rw [a, c, pow_succ]
    field_simp
    linear_combination h

lemma v_gap (hx : x ∈ D K p r) (hy : y ∈ H K p s) (h : s < r) :
    v p (x - y) = a p r := by
  have he : y / x ∈ D K p r := by
    apply mem_sdiff.mpr
    refine ⟨mem_H.mpr (by rw [div_pow, mem_H.mp (H_mono h.le hy), mem_H.mp (D_H hx), div_one]), ?_⟩
    intro h'
    have h'' := mem_H.mp h'
    rw [div_pow, mem_H.mp (H_mono (show s ≤ r - 1 by omega) hy), one_div, inv_eq_one] at h''
    exact (mem_sdiff.mp hx).2 (mem_H.mpr h'')
  rw [show x - y = (1 - y / x) * x by field_simp [H_ne (D_H hx)],
      v_mul (sub_ne_zero.mpr (D_ne he).symm) (H_ne (D_H hx)), H_v (D_H hx), add_zero, v_D hp hζ he]

lemma sum_D (hx : x ∈ D K p r) : ∑ y ∈ D K p r, v p (x - y) = r - c p := by
  cases r with
  | zero => exact False.elim ((mem_sdiff.mp hx).2 (D_H hx))
  | succ r =>
    have h := sum_sdiff (H_mono (K := K) (p := p) (Nat.le_succ r)) (f := fun y ↦ v p (x - y))
    rw [sum_H hp hζ (D_H hx), sum_congr rfl (g := fun _ ↦ a p (r + 1))
      (fun y hy ↦ v_gap hp hζ hx hy (Nat.lt_succ_self r)), sum_const, nsmul_eq_mul, card_H hζ,
      Nat.cast_pow, show (p : ℝ) ^ r * a p (r + 1) = c p by
        have : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
        rw [a, pow_succ]
        field_simp] at h
    exact eq_sub_of_add_eq h

omit hp hζ [CharZero K] [IsUltrametricDist K]
omit [Fact p.Prime] in
lemma D_pos (hx : x ∈ D K p r) : 0 < r := by
  cases r
  · exact False.elim ((mem_sdiff.mp hx).2 (D_H hx))
  exact Nat.succ_pos _
lemma pow_D (hx : x ∈ D K p s) (h : r < s) : x ^ (p ^ r) ∈ D K p (s - r) := by
  apply mem_sdiff.mpr
  constructor
  · rw [mem_H, ← pow_mul, ← pow_add, Nat.add_sub_of_le h.le]
    exact mem_H.mp (D_H hx)
  · intro h'
    apply (mem_sdiff.mp hx).2
    rw [mem_H, ← pow_mul, ← pow_add, show r + (s - r - 1) = s - 1 by omega] at h'
    exact mem_H.mpr h'
lemma D_of_pow (hs : r < s) (hx : x ^ (p ^ r) ∈ D K p (s - r)) : x ∈ D K p s := by
  apply mem_sdiff.mpr
  constructor
  · have h := mem_H.mp (D_H hx)
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hs.le] at h
    exact mem_H.mpr h
  · intro h
    apply (mem_sdiff.mp hx).2
    rw [mem_H, ← pow_mul, ← pow_add, show r + (s - r - 1) = s - 1 by omega]
    exact mem_H.mp h
lemma exists_D (hx : x ∈ H K p s) (hy : x ∉ H K p r) :
    ∃ l, r < l ∧ l ≤ s ∧ x ∈ D K p l := by
  obtain ⟨l, hls, h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one (mem_H.mp hx))
  have hz : x ∈ H K p l := mem_H.mpr (h ▸ pow_orderOf_eq_one x)
  have hl : r < l := lt_of_not_ge fun h' ↦ hy (H_mono h' hz)
  refine ⟨l, hl, hls, mem_sdiff.mpr ⟨hz, fun h' ↦ ?_⟩⟩
  have h'' := orderOf_dvd_of_pow_eq_one (mem_H.mp h')
  rw [h] at h''
  exact (pow_lt_pow_right₀ pgt (show l - 1 < l by omega)).not_ge
    (Nat.le_of_dvd (pow_pos ppos _) h'')

include hp hζ in
lemma v_pow_diff [CharZero K] [IsUltrametricDist K]
    (hx : x ∈ H K p s) (hy : y ∈ H K p s) (h : x ^ (p ^ r) ≠ y ^ (p ^ r)) :
    v p (x ^ (p ^ r) - y ^ (p ^ r)) = (p : ℝ) ^ r * v p (x - y) := by
  have hn : y / x ∉ H K p r := by
    rw [mem_H, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (H_ne hx))]
    exact h.symm
  have hd : y / x ∈ H K p s := by rw [mem_H, div_pow, mem_H.mp hx, mem_H.mp hy, div_one]
  obtain ⟨l, hl, _, hz⟩ := exists_D hd hn
  have he := v_D hp hζ (pow_D hz hl)
  have ht := v_D hp hζ hz
  rw [div_pow, one_sub_div (pow_ne_zero _ (H_ne hx)), v_div (sub_ne_zero.mpr h)
    (pow_ne_zero _ (H_ne hx)), v_pow, H_v hx, mul_zero, sub_zero] at he
  have hne : x ≠ y := fun e ↦ h (e ▸ rfl)
  rw [one_sub_div (H_ne hx), v_div (sub_ne_zero.mpr hne) (H_ne hx), H_v hx, sub_zero] at ht
  rw [he, ht, a, a, show (p : ℝ) ^ l = (p : ℝ) ^ r * (p : ℝ) ^ (l - r) by
    rw [← pow_add, Nat.add_sub_of_le hl.le]]
  have : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
  field_simp

def Balanced (p r s b : ℕ) (S : Finset K) : Prop :=
  S ⊆ D K p s ∧ ∀ y ∈ D K p (s - r), #{x ∈ S | x ^ (p ^ r) = y} = b

include hζ
lemma full_balanced (hr : r < s) : Balanced p r s (p ^ r) (D K p s) := by
  refine ⟨Subset.rfl, fun z hz ↦ ?_⟩
  have h : ∃ w : K, w ^ (p ^ r) = z := by
    obtain ⟨w, hw⟩ := hζ s
    have hn : IsPrimitiveRoot (w ^ (p ^ r)) (p ^ (s - r)) := by
      apply D_prim
      apply pow_D _ hr
      refine mem_sdiff.mpr ⟨mem_H.mpr hw.pow_eq_one, fun hf ↦ ?_⟩
      exact (pow_lt_pow_right₀ pgt (show s - 1 < s by omega)).not_ge
        (Nat.le_of_dvd (pow_pos ppos _) (hw.dvd_of_pow_eq_one _ (mem_H.mp hf)))
    obtain ⟨i, _, hi⟩ := hn.eq_pow_of_pow_eq_one (mem_H.mp (D_H hz))
    exact ⟨w ^ i, by rw [← pow_mul, mul_comm, pow_mul, hi]⟩
  obtain ⟨w, hw⟩ := h
  have hw' := H_ne (D_H (D_of_pow hr (hw ▸ hz : w ^ (p ^ r) ∈ D K p (s - r))))
  refine Eq.trans ?_ (card_H hζ r)
  symm
  apply card_bij (fun x _ ↦ x * w)
  · intro x hx
    have h' : (x * w) ^ (p ^ r) = z := by rw [mul_pow, mem_H.mp hx, hw, one_mul]
    exact mem_filter.mpr ⟨D_of_pow hr (h' ▸ hz), h'⟩
  · exact fun _ _ _ _ ↦ mul_right_cancel₀ hw'
  · intro x hx
    exact ⟨x / w, mem_H.mpr (by rw [div_pow, (mem_filter.mp hx).2, hw, div_self (H_ne (D_H hz))]),
      div_mul_cancel₀ _ hw'⟩

lemma exists_balanced {b : ℕ} (hr : r < s) (hb : b ≤ p ^ r) :
    ∃ S : Finset K, Balanced p r s b S := by
  have hsel (y : K) (hy : y ∈ D K p (s - r)) :
      ∃ T ⊆ {x ∈ D K p s | x ^ (p ^ r) = y}, #T = b :=
    exists_subset_card_eq (by rw [(full_balanced hζ hr).2 y hy]; exact hb)
  choose! T hT ht using hsel
  refine ⟨(D K p (s - r)).biUnion T, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hT y hy hxy)).1
  · rw [← ht y hy]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx
      rwa [← he, (mem_filter.mp (hT z hz hxz)).2]
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, hy, hx⟩, (mem_filter.mp (hT y hy hx)).2⟩

variable {S : Finset K} {q : ℕ}
lemma Balanced.compl (hr : r < s) (hS : Balanced p r s q S) :
    Balanced p r s (p ^ r - q) (D K p s \ S) := by
  refine ⟨sdiff_subset, fun y hy ↦ ?_⟩
  have h : {x ∈ D K p s \ S | x ^ (p ^ r) = y} = {x ∈ D K p s | x ^ (p ^ r) = y} \
    {x ∈ S | x ^ (p ^ r) = y} := by
    ext z
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [h, card_sdiff_of_subset (filter_subset_filter _ hS.1),
    (full_balanced hζ hr).2 y hy, hS.2 y hy]

lemma Balanced.size (hr : r < s) (hS : Balanced p r s q S) :
    (#S : ℝ) * a p s = (q : ℝ) / (p : ℝ) ^ r := by
  have h := sum_fiberwise_of_maps_to (g := fun z : K ↦ z ^ (p ^ r))
    (fun z hz ↦ pow_D (hS.1 hz) hr) (fun _ ↦ (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h, sum_congr rfl (g := fun _ ↦ (q : ℝ)) (fun y hy ↦ by rw [hS.2 y hy]),
    sum_const, nsmul_eq_mul, card_D hζ (by omega), a, c]
  have hp1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr preal).ne'
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
  rw [show (p : ℝ) ^ s = (p : ℝ) ^ r * (p : ℝ) ^ (s - r - 1) * p by
    rw [← pow_add, ← pow_succ, show r + (s - r - 1) + 1 = s by omega]]
  field_simp

include hp
lemma Balanced.distance [CharZero K] [IsUltrametricDist K] (hr : r < s) (hS : Balanced p r s q S)
    (hx : x ∈ D K p s) :
    ∑ z ∈ S, v p (x - z) =
    ((q : ℝ) / (p : ℝ) ^ r) * ((s : ℝ) - r - c p) + ∑ z ∈ S with z ^ (p ^ r) = x ^ (p ^ r),
    v p (x - z) := by
  have hm (z : K) (hz : z ∈ S) := pow_D (hS.1 hz) hr
  have h := sum_fiberwise_of_maps_to hm (fun z ↦ v p (x - z))
  have hx' := pow_D hx hr
  have h' := sum_D hp hζ hx'
  rw [← add_sum_erase _ _ hx', sub_self, v_zero, zero_add, Nat.cast_sub hr.le] at h'
  rw [← h, ← add_sum_erase _ _ hx', add_comm, ← h', mul_sum]
  congr 1
  apply sum_congr rfl
  intro y hy
  have hne := (mem_erase.mp hy).1.symm
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
  rw [sum_congr rfl (g := fun _ ↦ v p (x ^ (p ^ r) - y) / (p : ℝ) ^ r) (fun z hz ↦ ?_),
    sum_const, nsmul_eq_mul, hS.2 y (mem_erase.mp hy).2]
  · ring
  · obtain ⟨hz, he⟩ := mem_filter.mp hz
    rw [← he, v_pow_diff hp hζ (D_H hx) (D_H (hS.1 hz)) (he ▸ hne)]
    field_simp

lemma Balanced.lower [CharZero K] [IsUltrametricDist K] (hr : r < s) (hS : Balanced p r s q S)
    (hx : x ∈ D K p s) :
    ((q : ℝ) / (p : ℝ) ^ r) * ((s : ℝ) - r - c p) ≤ ∑ z ∈ S, v p (x - z) := by
  rw [hS.distance hp hζ hr hx]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro z hz
  by_cases h : x - z = 0
  · rw [h, v_zero]
  have hv := v_anti hp h (y := x) (by
    rw [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, H_norm (D_H hx), H_norm (D_H (hS.1 (mem_filter.mp hz).1))])
  rwa [H_v (D_H hx)] at hv

lemma Balanced.improved [CharZero K] [IsUltrametricDist K] (hr : r < s) (hS : Balanced p r s 1 S)
    (hx : x ∈ S) :
    ∑ z ∈ D K p s \ S, v p (x - z) =
    (1 - 1 / (p : ℝ) ^ r) * ((s : ℝ) - c p) + r / (p : ℝ) ^ r := by
  have hh := hS.1 hx
  have ht := hS.2 _ (pow_D hh hr)
  obtain ⟨z, hz⟩ := card_eq_one.mp ht
  have he : x = z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨hx, rfl⟩ :
    x ∈ ({z} : Finset K))
  have hu := hS.distance hp hζ hr hh
  rw [hz, ← he, sum_singleton, sub_self, v_zero, add_zero, Nat.cast_one] at hu
  have hv := sum_sdiff hS.1 (f := fun z ↦ v p (x - z))
  rw [hu, sum_D hp hζ hh] at hv
  linear_combination hv

end ScottishTwenty.Fourier
end
