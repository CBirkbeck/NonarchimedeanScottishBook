module
public import LocalPerfectoid.Questions.Q15.Product
import Mathlib.Tactic.Ring

/-! # Uniform control of the complementary products modulo a linear factor

Modulo the ith linear factor p equals the lift of aᵢ. Every other
linear factor therefore divides the lift of its own residue. The
weighted total b bounds the divisibility at all finite stages at once.
-/

@[expose] public section
noncomputable section
namespace ScottishFifteen

/-- One more digit of precision suffices to certify regularity. -/
theorem detect {A : Type} [CommRing A] (π : A) [IsAdicComplete (Ideal.span {π}) A]
    {a x y : A} (ha : Regular a π) (k : ℕ)
    (h : Ideal.Quotient.mk (Ideal.span {a}) y ∣ Ideal.Quotient.mk (Ideal.span {a}) (π ^ k))
    (he : π ^ (k + 1) ∣ x - y) : Regular a x := by
  obtain ⟨z, hz⟩ := he
  obtain ⟨v, hv⟩ := h
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hu := unit_adjust π (z * t)
  have hr : Regular a (π ^ k * (π * (z * t) + 1)) := (ha.pow_right _).mul
    (fun u h ↦ h.trans
      (by simpa using mul_dvd_mul_right (show π * (z * t) + 1 ∣ (1 : A) from hu.dvd) u))
  apply hr.of_dvd_image
  refine ⟨Ideal.Quotient.mk (Ideal.span {a}) t, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hv
  rw [show π ^ k * (π * (z * t) + 1) - x * t = π ^ k - y * t by
    rw [sub_eq_iff_eq_add.mp hz, pow_succ]; ring]
  exact hv

namespace Obstruction
open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] [ValuationRing V] (D : Obstruction p V)
local notation "R" => WittVector p V
local notation "τ" => teichmuller p

private theorem diff {x y : V} (h : y ∣ x ∧ ¬x ∣ y) :
    τ y - τ x ∣ τ y := by
  obtain ⟨⟨z, rfl⟩, hn⟩ := h
  have hu : ¬IsUnit z := fun he ↦ hn
    (by simpa using mul_dvd_mul_left y (show z ∣ (1 : V) from he.dvd))
  have h' : IsUnit (1 - τ z) := by
    apply unit_reduction
    rw [map_sub, map_one]
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self z).resolve_left hu
  rw [map_mul, show τ y - τ y * τ z = τ y * (1 - τ z) by rw [mul_sub, mul_one]]
  simpa using mul_dvd_mul_left (τ y) (show 1 - τ z ∣ (1 : R) from h'.dvd)

theorem other_factor (i j : ℕ) (h : i ≠ j) :
    let q := Ideal.Quotient.mk (Ideal.span {D.factor i})
    q (D.factor j) ∣ q (τ (D.a j)) := by
  let q := Ideal.Quotient.mk (Ideal.span {D.factor i})
  have he : q (τ (D.a i)) = q (p : R) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have hd : τ (D.a j) - τ (D.a i) ∣ τ (D.a j) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact diff (D.strict i j h)
    have h' := D.strict j i h
    rw [← neg_sub, neg_dvd]; exact (diff h').trans (map_dvd τ h'.1)
  change q (τ (D.a j) - p) ∣ _
  rw [map_sub, ← he, ← map_sub]
  exact map_dvd q hd

theorem prefix_div (i n : ℕ) (hi : i < n) :
    ∃ y : R, D.partialProduct n = D.factor i ^ (p ^ (i + 1)) * y ∧
      Ideal.Quotient.mk (Ideal.span {D.factor i}) y ∣
        Ideal.Quotient.mk (Ideal.span {D.factor i}) (τ D.b) := by
  let q := Ideal.Quotient.mk (Ideal.span {D.factor i})
  let s := (range n).erase i
  refine ⟨τ (D.tail n) * ∏ j ∈ s, D.factor j ^ (p ^ (j + 1)), ?_, ?_⟩
  · rw [mul_left_comm, partialProduct, weight]
    exact congrArg _ (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  rw [← D.mass_tail n, mass, map_mul τ, mul_comm _ (τ (D.tail n)), map_mul q, map_mul q]
  apply mul_dvd_mul_left
  rw [map_prod, map_prod, map_prod]
  apply dvd_trans _ (prod_dvd_prod_of_subset s _ _ (erase_subset i _))
  apply prod_dvd_prod_of_dvd
  intro j hj
  rw [map_pow, map_pow, map_pow]
  exact pow_dvd_pow_of_dvd (D.other_factor i j (ne_comm.mp (mem_erase.mp hj).1)) _

end Obstruction
end ScottishFifteen
end
