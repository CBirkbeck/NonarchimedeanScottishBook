module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Compatible roots of a difference in mixed characteristic

The first step of the proposed mixed-characteristic example for Problem 2.
In a complete ultrametric ring, compatible sequences do not generally remain
compatible after subtraction. Raising deeper differences to increasing powers
gives exact compatibility in the limit. Only the binomial estimate uses primality.
-/

@[expose] public section
open Filter Topology

namespace LocalPerfectoid.Mixed

variable {p : ℕ}

private theorem sub_congr {A : Type*} [CommRing A] (hp : p.Prime) (x y : A) :
    (p : A) ∣ (x - y) ^ p - (x ^ p - y ^ p) := by
  have h := add_pow_prime_eq hp (x - y) y
  rw [sub_add_cancel] at h
  nth_rw 1 [h]
  refine ⟨-((x - y) * y * ∑ k ∈ Finset.Ioo 0 p,
    (x - y) ^ (k - 1) * y ^ (p - k - 1) * (↑(p.choose k / p) : A)), ?_⟩
  ring

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [NormMulClass R]
  [IsUltrametricDist R]

private def integral (R : Type*) [NormedCommRing R] [NormOneClass R] [NormMulClass R]
    [IsUltrametricDist R] : Subring R where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := by simpa using (show ‖x‖ ≤ 1 from hx)
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

/-- A difference of two powers and the corresponding power of a difference
become uniformly close after applying the same iterated power to both. -/
theorem binomial_estimate (hp : p.Prime) {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖((x - y) ^ p) ^ (p ^ n) - (x ^ p - y ^ p) ^ (p ^ n)‖ ≤ ‖(p : R)‖ ^ (n + 1) := by
  let B := integral R
  obtain ⟨e, he⟩ := dvd_sub_pow_of_dvd_sub
    (sub_congr hp (⟨x,hx⟩ : B) (⟨y,hy⟩ : B)) n
  have h := congrArg (B.subtype) he
  simp only [map_pow, map_sub, map_mul, map_natCast] at h
  change ((x - y) ^ p) ^ (p ^ n) - (x ^ p - y ^ p) ^ (p ^ n) =
    (p : R) ^ (n + 1) * (e : R) at h
  rw [h, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) e.property

/-- The finite-level approximation to the corrected difference at depth r. -/
def approx (p : ℕ) (x y : ℕ → R) (r n : ℕ) : R :=
  (x (r + n) - y (r + n)) ^ (p ^ n)

theorem approx_bound (p : ℕ) {x y : ℕ → R}
    (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1) (r n : ℕ) :
    ‖approx p x y r n‖ ≤ 1 := by
  rw [approx, norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hx _) (by rw [norm_neg]; exact hy _))

theorem approx_step (hp : p.Prime) {x y : ℕ → R}
    (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (hxp : ∀ n, x (n+1) ^ p = x n) (hyp : ∀ n, y (n+1) ^ p = y n)
    (r n : ℕ) :
    dist (approx p x y r n) (approx p x y r (n+1)) ≤ ‖(p : R)‖ ^ (n+1) := by
  have h := binomial_estimate hp (hx (r+n+1)) (hy (r+n+1)) n
  rw [hxp, hyp] at h
  rw [dist_comm, dist_eq_norm, approx, approx, ← Nat.add_assoc, pow_succ' p, pow_mul]
  exact h

omit [NormOneClass R] [NormMulClass R] in
private theorem tail_bound {u : ℕ → R} {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ n, dist (u n) (u (n+1)) ≤ b ^ (n+1)) (n m : ℕ) (hnm : n ≤ m) :
    dist (u n) (u m) ≤ b ^ (n+1) := by
  induction m, hnm using Nat.le_induction with
  | base => rw [dist_self]; exact pow_nonneg hb _
  | succ m hm ih =>
    exact (IsUltrametricDist.dist_triangle_max _ (u m) _).trans <| max_le ih
      ((h m).trans (pow_le_pow_of_le_one hb hb'.le (Nat.succ_le_succ hm)))

variable [CompleteSpace R]

/-- A compatible system representing the corrected difference. Each level has
the stated approximation with an error bound independent of the level. -/
theorem corrected_difference (hp : p.Prime) (hsmall : ‖(p : R)‖ < 1) {x y : ℕ → R}
    (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (hxp : ∀ n, x (n+1) ^ p = x n) (hyp : ∀ n, y (n+1) ^ p = y n) :
    ∃ q : ℕ → R, (∀ r, Tendsto (approx p x y r) atTop (𝓝 (q r))) ∧
      (∀ r, q (r+1) ^ p = q r) ∧ (∀ r, ‖q r‖ ≤ 1) ∧
      (∀ r n, ‖q r - approx p x y r n‖ ≤ ‖(p : R)‖ ^ (n+1)) ∧
      (∀ r, ‖q r - (x r - y r)‖ ≤ ‖(p : R)‖) := by
  have bound := fun r => tail_bound (norm_nonneg _) hsmall (approx_step hp hx hy hxp hyp r)
  have lim : ∀ r, ∃ z, Tendsto (approx p x y r) atTop (𝓝 z) := by
    intro r
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_tendsto_0' _ (bound r)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hsmall).comp
        (tendsto_add_atTop_nat 1))
  choose q hq using lim
  have err : ∀ r n, ‖q r - approx p x y r n‖ ≤ ‖(p : R)‖ ^ (n+1) := by
    intro r n
    rw [← dist_eq_norm, dist_comm]
    refine le_of_tendsto (tendsto_const_nhds.dist (hq r)) ?_
    exact (eventually_ge_atTop n).mono (fun m hm => bound r n m hm)
  refine ⟨q, hq, ?_, fun r => le_of_tendsto' (hq r).norm (approx_bound p hx hy r),
    err, fun r => by simpa [approx] using err r 0⟩
  intro r
  have h : (fun n => approx p x y (r+1) n ^ p) =
      (approx p x y r) ∘ (fun n => n+1) := by
    funext n
    simp only [Function.comp_apply, approx, ← pow_mul, ← pow_succ]
    rw [show r+1+n = r+(n+1) by omega]
  exact tendsto_nhds_unique ((hq (r+1)).pow p) (h.symm ▸
    (hq r).comp (tendsto_add_atTop_nat 1))


omit [CompleteSpace R] [IsUltrametricDist R] in
private theorem norm_inv_eq_one (u : Rˣ) (hu : ‖(u : R)‖ = 1) :
    ‖(↑(u⁻¹) : R)‖ = 1 := by
  have h := congrArg norm u.inv_mul
  rwa [norm_mul, hu, mul_one, norm_one] at h

omit [CompleteSpace R] [IsUltrametricDist R] in
private theorem integral_quotient {x z : R} (hx : IsUnit x) (h : ‖z‖ ≤ ‖x‖) :
    ∃ e : R, z = x * e ∧ ‖e‖ ≤ 1 := by
  let e := (↑(hx.unit⁻¹) : R) * z
  have he : z = x * e := (hx.unit.mul_inv_cancel_left z).symm
  refine ⟨e, he, ?_⟩
  rw [he, norm_mul] at h
  have : Nontrivial R := ⟨1, 0, fun heq => by simpa using congrArg norm heq⟩
  exact le_of_mul_le_mul_left (h.trans (mul_one _).symm.le) (norm_pos_iff.mpr hx.ne_zero)

theorem close_unit {x z : R} (hx : IsUnit x) (h : ‖z - x‖ < ‖x‖) :
    ∃ u : Rˣ, z = x * (u : R) ∧ ‖(u : R) - 1‖ < 1 ∧
      ‖(u : R)‖ = 1 ∧ ‖(↑(u⁻¹) : R)‖ = 1 := by
  let d := (↑(hx.unit⁻¹) : R) * (z-x)
  have hd : x * d = z - x := hx.unit.mul_inv_cancel_left _
  have hs : ‖d‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (norm_nonneg x)
    rwa [← norm_mul, hd, mul_one]
  let u := Units.oneSub (-d) (by rw [norm_neg]; exact hs)
  have hu : (u : R) = 1 + d := by simp only [u, Units.val_oneSub, sub_neg_eq_add]
  have hnorm : ‖(u : R)‖ = 1 := by
    rw [hu, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hs.ne'),
      norm_one, max_eq_left hs.le]
  refine ⟨u, ?_, ?_, hnorm, norm_inv_eq_one u hnorm⟩
  · rw [hu, mul_add, hd, mul_one, add_sub_cancel]
  · rwa [hu, add_sub_cancel_left]

/-- The mixed-characteristic functions of §1. Here `w` and `t` are chosen towers of
roots of a scalar and a parameter. The corrected tower agrees with the naive
difference modulo p at every level. At level zero the sum with the parameter
is the square of the scalar times a unit congruent to one. -/
theorem mixed_roots (hp : p.Prime) (hpunit : IsUnit (p : R)) {w t : ℕ → R}
    (hw : ∀ n, ‖w n‖ ≤ 1) (ht : ∀ n, ‖t n‖ ≤ 1)
    (hwp : ∀ n, w (n+1) ^ p = w n) (htp : ∀ n, t (n+1) ^ p = t n)
    (hwu : IsUnit (w 0)) (hlarge : ‖(p : R)‖ < ‖w 0‖ ^ 2) (hsmall : ‖w 0‖ ^ 2 < 1) :
    ∃ (q : ℕ → R) (u : Rˣ),
      (∀ r, Tendsto (fun n : ℕ => (w (r+n) ^ 2 - t (r+n)) ^ (p ^ n)) atTop (𝓝 (q r))) ∧
      (∀ r, q (r+1) ^ p = q r) ∧ (∀ r, ‖q r‖ ≤ 1) ∧
      (∀ r, ∃ e : R, ‖e‖ ≤ 1 ∧ q r = w r ^ 2 - t r + p * e) ∧
      t 0 + q 0 = w 0 ^ 2 * (u : R) ∧ ‖(u : R) - 1‖ < 1 ∧
      ‖(u : R)‖ = 1 ∧ ‖(↑(u⁻¹) : R)‖ = 1 := by
  obtain ⟨q, hq, hqp, hb, -, he⟩ := corrected_difference hp (hlarge.trans hsmall)
    (x := fun r => w r ^ 2) (y := t)
    (fun r => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw _)) ht
    (fun r => by rw [pow_right_comm, hwp]) htp
  have hsum : ‖t 0 + q 0 - w 0 ^ 2‖ < ‖w 0 ^ 2‖ := by
    rw [norm_pow, show t 0 + q 0 - w 0 ^ 2 = q 0 - (w 0 ^ 2 - t 0) by ring]
    exact (he 0).trans_lt hlarge
  obtain ⟨u, hu⟩ := close_unit (hwu.pow 2) hsum
  refine ⟨q, u, hq, hqp, hb, ?_, hu⟩
  intro r
  obtain ⟨e, hes, heb⟩ := integral_quotient hpunit (he r)
  exact ⟨e, heb, by rw [← hes, add_sub_cancel]⟩

variable {S : Type*} [NormedCommRing S] [NormOneClass S] [NormMulClass S]
  [IsUltrametricDist S] [CompleteSpace S]

omit [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] [CompleteSpace R] in
/-- In a complete Laurent extension where the image of the parameter is a unit
of norm one, all corrected roots are units of norm one, including their inverses. -/
theorem laurent_units (hp : p.Prime) (f : R →+* S) (hf : ∀ a : R, ‖f a‖ = ‖a‖)
    {q : ℕ → R} (hqp : ∀ r, q (r+1) ^ p = q r)
    {t : R} (ht : IsUnit (f t)) (htn : ‖t‖ = 1) (hs : ‖t + q 0‖ < 1) :
    ∀ r, ∃ v : Sˣ, (v : S) = f (q r) ∧ ‖(v : S)‖ = 1 ∧ ‖(↑(v⁻¹) : S)‖ = 1 := by
  have hd : ‖f (q 0) - -f t‖ < ‖-f t‖ := by
    rwa [sub_neg_eq_add, add_comm, ← map_add, hf, norm_neg, hf, htn]
  obtain ⟨u, hu, -, hun, -⟩ := close_unit ht.neg hd
  have h : ∀ r, IsUnit (f (q r)) ∧ ‖f (q r)‖ = 1 := by
    intro r
    induction r with
    | zero =>
      rw [hu, norm_mul, hun, norm_neg, hf, htn, mul_one]
      exact ⟨ht.neg.mul u.isUnit, rfl⟩
    | succ r ih =>
      have he : f (q (r+1)) ^ p = f (q r) := by rw [← map_pow, hqp]
      refine ⟨(isUnit_pow_iff hp.ne_zero).mp (he.symm ▸ ih.1), ?_⟩
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp
        (by rw [← norm_pow, he, ih.2, one_pow])
  intro r
  obtain ⟨hu', hn⟩ := h r
  exact ⟨hu'.unit, rfl, hn, norm_inv_eq_one hu'.unit hn⟩

end LocalPerfectoid.Mixed
