module
public import LocalPerfectoid.Questions.Q21.DivisorBound
import Mathlib.Tactic.Ring

/-! # Lifting a bounded polynomial division through a principal quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber TauCeti.Localization Polynomial Topology Filter

variable {D : Type} [CommRing D] {s f : D}
local notation "Loc" => Localization.Away s

theorem graph_eval (s f : D) :
    aeval (divBy f s : Localization.Away s) (graph s f) = 0 := by
  rw [graph, map_sub, map_mul, aeval_X, aeval_C, aeval_C, algebraMap_mul_divBy, sub_self]

theorem eval_surj (hs : s = 1 ∨ f = 1) (x : Loc) :
    ∃ q : D[X], aeval (divBy f s : Loc) q = x := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
  rcases hs with rfl | rfl
  · rw [map_one, one_pow, mul_one] at ha
    exact ⟨C a, by rw [aeval_C, ha]⟩
  refine ⟨C a * X ^ n, ?_⟩
  rw [map_mul, aeval_C, map_pow, aeval_X, ← ha, mul_assoc, ← mul_pow, algebraMap_mul_divBy, map_one,
    one_pow, mul_one]

theorem graph_dvd (hs : s = 1 ∨ f = 1) (q : D[X])
    (hq : aeval (divBy f s : Loc) q = 0) : graph s f ∣ q := by
  let I := Ideal.span ({graph s f} : Set D[X])
  let m := Ideal.Quotient.mk I
  let g := m.comp C
  have he : g s * m X = g f := by
    have h : m (graph s f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [graph, map_sub, map_mul, sub_eq_zero] at h
  have hu : IsUnit (g s) := by
    rcases hs with h | h
    · rw [h, map_one]; exact isUnit_one
    rw [h, map_one] at he
    exact IsUnit.of_mul_eq_one _ he
  let l : Loc →+* D[X] ⧸ I := IsLocalization.Away.lift s hu
  have hl (a : D) : l (algebraMap D Loc a) = g a := IsLocalization.Away.lift_eq _ _ _
  have hh : l.comp (aeval (R := D) (divBy f s : Loc)).toRingHom = m := by
    apply Polynomial.ringHom_ext
    · intro a
      change l (aeval _ (C a)) = _
      rw [aeval_C, hl]
      rfl
    change l (aeval _ X) = _
    rw [aeval_X]
    apply hu.mul_left_cancel
    rw [he, ← hl, ← map_mul, algebraMap_mul_divBy, hl]
  apply Ideal.mem_span_singleton.mp
  change q ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change m q = _
  rw [← hh]
  change l (aeval _ q) = _
  rw [hq, map_zero]

theorem lift_coeff (z : D) (q : D[X]) (U : Set D) (h0 : 0 ∈ U)
    (h : ∀ i, Ideal.Quotient.mk (Ideal.span ({z} : Set D)) (q.coeff i) ∈
      Ideal.Quotient.mk (Ideal.span ({z} : Set D)) '' U) :
    ∃ a b : D[X], q = a + C z * b ∧ ∀ i, a.coeff i ∈ U := by
  classical
  choose c hc he using h
  let a := ∑ i ∈ q.support, monomial i (c i)
  have ha (n : ℕ) : a.coeff n = if n ∈ q.support then c n else 0 := by
    simp [a, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  have hd : C z ∣ q - a := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    rw [coeff_sub, ha]
    split
    · apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, he, sub_self]
    · rename_i h
      rw [notMem_support_iff.mp h, sub_zero]
      exact dvd_zero _
  obtain ⟨b, hb⟩ := hd
  refine ⟨a, b, ?_, fun n ↦ ?_⟩
  · rw [← hb, add_sub_cancel]
  rw [ha]
  split
  · exact hc _
  · exact h0

end ScottishTwentyOne.TameRoot
end
