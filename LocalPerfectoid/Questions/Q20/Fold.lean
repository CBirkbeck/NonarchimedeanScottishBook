module
public import LocalPerfectoid.Questions.Q20.FourierApprox
import Mathlib.Tactic.Ring

/-! # Compatible representatives and carries on the p-primary roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
  {s r : ℕ} {x y : K} {ι : Type*} [Fintype ι]

structure Roots (p : ℕ) (K : Type*) [NormedField K] where
  root : ℕ → K
  prim : ∀ s, IsPrimitiveRoot (root s) (p ^ s)
  compat : ∀ s, root (s + 1) ^ p = root s

theorem roots_exists (ξ : PadicAlgCl p) (hξ : ξ ∈ D (PadicAlgCl p) p 1) :
    ∃ T : Roots p (PadicAlgCl p), T.root 1 = ξ := by
  let B (n : ℕ) := ↥(D (PadicAlgCl p) p (n + 1))
  have next (n : ℕ) (z : B n) : ∃ y : B (n + 1), y.val ^ p = z.val := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z.val (ppos (p := p))
    have ht : w ∈ D (PadicAlgCl p) p (n + 1 + 1) := by
      apply D_of_pow (r := 1) (by omega)
      rw [pow_one, hw, Nat.succ_sub_one]
      exact z.property
    exact ⟨⟨_, ht⟩, hw⟩
  let u : ∀ n, B n := Nat.rec (motive := B) ⟨ξ, hξ⟩ (fun n z ↦ (next n z).choose)
  let w : ℕ → PadicAlgCl p := fun s ↦ Nat.casesOn s 1 (fun n ↦ (u n).val)
  refine ⟨⟨w, ?_, ?_⟩, rfl⟩
  · rintro (_ | s)
    · simp [w]
    exact D_prim (u s).property
  · rintro (_ | s)
    · exact (by simpa using mem_H.mp (D_H hξ) : ξ ^ p = 1)
    exact (next s (u s)).choose_spec

namespace Roots

variable (T : Roots p K)

def code (s : ℕ) (z : K) : ℕ :=
  if h : z ∈ H K p s then ((T.prim s).eq_pow_of_pow_eq_one (mem_H.mp h)).choose else 0

theorem spec (hx : x ∈ H K p s) : T.code s x < p ^ s ∧ (T.root s) ^ (T.code s x) = x := by
  unfold code
  rw [dite_eq_left hx]
  exact ((T.prim s).eq_pow_of_pow_eq_one (mem_H.mp hx)).choose_spec

theorem code_succ (hx : x ∈ H K p s) : T.code (s + 1) x = p * T.code s x := by
  have h := H_mono (Nat.le_succ _) hx
  apply (T.prim (s + 1)).pow_inj (T.spec h).1
  · rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (T.spec hx).1 ppos
  rw [(T.spec h).2, pow_mul, T.compat, (T.spec hx).2]

def carry (t : ι → K) : ℕ :=
  if h : ∃ n, ∀ i, t i ∈ H K p n then (∑ i, T.code h.choose (t i)) / p ^ h.choose else 0

theorem carry_mono {t : ι → K} (ht : ∀ i, t i ∈ H K p s) (hs : s ≤ r) :
    (∑ i, T.code r (t i)) / p ^ r = (∑ i, T.code s (t i)) / p ^ s := by
  induction r, hs using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    rw [sum_congr rfl (g := fun i ↦ p * T.code r (t i))
      (fun i _ ↦ T.code_succ (H_mono hr (ht i))), ← mul_sum, pow_succ',
        Nat.mul_div_mul_left _ _ ppos, ih]

theorem carry_eq {t : ι → K} (ht : ∀ i, t i ∈ H K p s) :
    T.carry t = (∑ i, T.code s (t i)) / p ^ s := by
  have h : ∃ n, ∀ i, t i ∈ H K p n := ⟨s, ht⟩
  unfold carry
  rw [dite_eq_left h]
  rcases le_total s h.choose with hh | hh
  · exact T.carry_mono ht hh
  exact (T.carry_mono h.choose_spec hh).symm

theorem product_mem {t : ι → K} (ht : ∀ i, t i ∈ H K p s) :
    (∏ i, t i) ∈ H K p s := by
  rw [mem_H, ← prod_pow]
  exact prod_eq_one fun i _ ↦ mem_H.mp (ht i)

theorem sum_code {t : ι → K} (ht : ∀ i, t i ∈ H K p s) :
    ∑ i, T.code s (t i) = T.code s (∏ i, t i) + p ^ s * T.carry t := by
  let m := ∑ i, T.code s (t i)
  have h : T.code s (∏ i, t i) = m % (p ^ s) := by
    apply (T.prim s).pow_inj (T.spec (product_mem ht)).1 (Nat.mod_lt _ (pow_pos ppos _))
    rw [(T.spec (product_mem ht)).2]
    have hh : T.root s ^ m = ∏ i, t i := by
      rw [show m = _ from rfl, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun i _ ↦ (T.spec (ht i)).2
    rw [← hh]
    conv_lhs => rhs; rw [← Nat.mod_add_div m (p ^ s)]
    rw [pow_add, pow_mul, (T.prim s).pow_eq_one, one_pow, mul_one]
  rw [h, T.carry_eq ht]
  exact (Nat.mod_add_div m (p ^ s)).symm

end Roots

variable {R : Type*} [CommRing R]

def over (p s : ℕ) (A : ι → K → R) (z : K) : R :=
  ∑ t : ι → ↥(H K p s), if ∏ i, (t i : K) = z then ∏ i, A i (t i) else 0

omit [Fact p.Prime] in
theorem over_coe (E : Subfield K) (A : ι → K → E) (z : K) :
    E.subtype (over p s A z) = folded p s (fun i y ↦ E.subtype (A i y)) z := by
  simp only [over, folded, map_sum, apply_ite, map_prod, map_zero]

/-- Fold a product after multiplying the term for each tuple by the
inverse of the corresponding carry power. -/
theorem fold_identity {B : Type*} [CommRing B] (T : Roots p K) (A : ι → K → B)
    (φ : B →+* R) (U v : R)
    (hu : U ^ (p ^ s) * v = 1) :
    (∑ t : ι → ↥(H K p s),
      (∏ i, (φ (A i (t i)) * U ^ (T.code s (t i)))) * v ^ T.carry (fun i ↦ (t i : K))) =
    ∑ z ∈ H K p s, φ (over p s A z) * U ^ (T.code s z) := by
  simp_rw [over, map_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have ht (i : ι) : (t i : K) ∈ H K p s := (t i).property
  rw [sum_eq_single (∏ i, (t i : K))]
  · rw [ite_eq_left rfl, map_prod, prod_mul_distrib, prod_pow_eq_pow_sum, T.sum_code ht, pow_add,
      pow_mul, mul_assoc, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  · intro z _ h
    rw [ite_eq_right h.symm, map_zero, zero_mul]
  · exact fun h ↦ False.elim (h (Roots.product_mem ht))

end ScottishTwenty.Fourier
end
