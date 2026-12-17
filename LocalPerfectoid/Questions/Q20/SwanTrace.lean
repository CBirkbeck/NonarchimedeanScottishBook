module
public import LocalPerfectoid.Questions.Q20.SwanFibre
import Mathlib.Tactic.Ring

/-! # Descent of weighted traces of simultaneous square and cube roots -/

@[expose] public section
namespace ScottishTwenty.SwanAscent
open Polynomial Descent Finset

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra A B]
    [Algebra A R] {ι : Type} [Fintype ι] [Algebra.IsIntegral A B]
    (g : ι → B →ₐ[A] R)
    (ht : ∀ x, ∃ a : A, (∑ i, g i x) = algebraMap A R a)

include ht in
theorem weighted [IsReduced R] [Algebra.IsIntegral A R] (hs : SwanSeminormal A)
    (hinj : Function.Injective (algebraMap A R))
    {a b : B} (y : ι → R) (hy : ∀ i, y i ^ 2 = g i a) (hz : ∀ i, y i ^ 3 = g i b) (v : B) :
    ∃ c, algebraMap A R c = ∑ i, g i v * y i := by
  apply integral_descent hinj hs
  intro q hq
  obtain ⟨s, Q, hs, hQ⟩ := recover q (Algebra.IsIntegral.isIntegral a) g y hy
  obtain ⟨c, hc⟩ := ht (v * (b * aeval a Q))
  refine ⟨s, -c, hs, ?_⟩
  rw [map_neg, sub_neg_eq_add, ← hc, mul_sum, ← sum_add_distrib]
  apply Ideal.sum_mem
  intro i _
  have h := Ideal.mul_mem_left _ (g i v) (hQ i)
  rw [hz, aeval_algHom_apply] at h
  rw [map_mul, map_mul]
  convert h using 1
  ring

variable {κ : Type} [Fintype κ] [DecidableEq ι]

include ht in
theorem obtain_root [IsReduced R] [Algebra.IsIntegral A R] (hs : SwanSeminormal A)
    (hinj : Function.Injective (algebraMap A R)) (e : ι) (he : Function.Injective (g e))
    (u v : κ → B) (h : ∀ i, (∑ j, g e (u j) * g i (v j)) = if i = e then 1 else 0)
    {a b : B} (y : ι → R) (hy : ∀ i, y i ^ 2 = g i a) (hz : ∀ i, y i ^ 3 = g i b) :
    ∃ z, z ^ 2 = a ∧ z ^ 3 = b := by
  choose c hc using fun j ↦ weighted g ht hs hinj y hy hz (v j)
  let z := ∑ j, u j * algebraMap A B (c j)
  have he' : g e z = y e := by
    unfold z
    simp only [map_sum, map_mul, AlgHom.commutes, hc, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, h]
    simp
  exact ⟨z, he (by rw [map_pow, he', hy]), he (by rw [map_pow, he', hz])⟩

end ScottishTwenty.SwanAscent
end
