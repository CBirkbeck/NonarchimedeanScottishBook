module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Cancellation modulo a family of non-prime elements -/

@[expose] public section
namespace ScottishFifteen

variable {A : Type} [CommRing A] {a b c : A}

/-- Multiplication by b is injective modulo a. -/
def Regular (a b : A) : Prop := ∀ z, a ∣ b * z → a ∣ z

namespace Regular

theorem pow_right (h : Regular a b) (k : ℕ) : Regular a (b ^ k) := by
  induction k with
  | zero => intro z hz; simpa using hz
  | succ n ih =>
    intro z hz
    rw [pow_succ', mul_assoc] at hz
    exact ih z (h _ hz)

theorem pow_left [IsDomain A] (ha : a ≠ 0) (h : Regular a b) (k : ℕ) :
    Regular (a ^ k) b := by
  induction k with
  | zero => intro z _; rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    intro z hz
    obtain ⟨u, rfl⟩ := h z ((dvd_pow_self a (Nat.succ_ne_zero n)).trans hz)
    rw [pow_succ', mul_left_comm, mul_dvd_mul_iff_left ha] at hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ hz)

theorem mul (h : Regular a b) (h' : Regular a c) : Regular a (b * c) := by
  intro z hz
  rw [mul_assoc] at hz
  exact h' _ (h _ hz)

theorem of_dvd (h : Regular a c) (hb : b ∣ c) : Regular a b := by
  intro z hz
  exact h z (hz.trans (mul_dvd_mul_right hb _))

theorem of_dvd_image (h : Regular a c)
    (hb : Ideal.Quotient.mk (Ideal.span {a}) b ∣ Ideal.Quotient.mk (Ideal.span {a}) c) :
    Regular a b := by
  let q := Ideal.Quotient.mk (Ideal.span {a})
  intro z hz
  apply h
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul] at hz ⊢
  obtain ⟨w, hw⟩ := hb
  rw [hw, mul_comm _ w, mul_assoc, hz, mul_zero]

theorem product {ι : Type} {u : ι → A} (s : Finset ι) (h : ∀ i ∈ s, Regular a (u i)) :
    Regular a (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z hz; simpa using hz
  | @insert i s _ ih =>
    rw [Finset.prod_insert ‹_›]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Simultaneous divisibility by pairwise regular elements. -/
theorem prod_dvd {ι : Type} (u : ι → A) (h : ∀ i j, i ≠ j → Regular (u i) (u j))
    (s : Finset ι) {x : A} (hd : ∀ i ∈ s, u i ∣ x) :
    ∏ i ∈ s, u i ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_dvd _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hs := ih fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)
    obtain ⟨z, rfl⟩ := hs
    rw [mul_comm]
    exact mul_dvd_mul_left _ (product s (u := u)
      (fun j hj ↦ h i j (by rintro rfl; exact hi hj)) z (hd i (Finset.mem_insert_self i s)))

end Regular
end ScottishFifteen
