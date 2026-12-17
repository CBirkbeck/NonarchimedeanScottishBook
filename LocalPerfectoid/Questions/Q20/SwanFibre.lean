module
public import LocalPerfectoid.Questions.Q20.TwentyDescentSwan
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! # Recovering a simultaneous square and cube root on each reduced fibre -/

@[expose] public section
namespace ScottishTwenty.SwanAscent
open Polynomial Descent

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra A B]
    [Algebra A R] {ι : Type}

lemma separate (q : Ideal A) (x : ι → R) (n : ℕ) (f : A[X]) (k : ℕ)
    (h : f.coeff n ∉ q) (he : ∀ i, x i ^ k * aeval (x i) f ∈ q.map (algebraMap A R)) :
    ∃ m : ℕ, ∃ s : A, ∃ Q : A[X], s ∉ q ∧
      ∀ i, x i ^ m * (x i * aeval (x i) Q + algebraMap A R s) ∈ q.map (algebraMap A R) := by
  induction n generalizing f k with
  | zero =>
    refine ⟨k, _, f.divX, h, fun i ↦ ?_⟩
    have hi := congrArg (aeval (x i)) (X_mul_divX_add f)
    rw [map_add, map_mul, aeval_X, aeval_C] at hi
    rw [hi]; exact he i
  | succ n ih =>
    by_cases h₀ : f.coeff 0 ∈ q
    · apply ih f.divX (k + 1) (by rwa [coeff_divX])
      intro i
      have hi := congrArg (aeval (x i)) (X_mul_divX_add f)
      rw [map_add, map_mul, aeval_X, aeval_C] at hi
      have hj := he i
      rw [← hi, mul_add, ← mul_assoc, ← pow_succ] at hj
      have hsub := (q.map (algebraMap A R)).sub_mem hj
        ((q.map (algebraMap A R)).mul_mem_left (x i ^ k) (Ideal.mem_map_of_mem _ h₀))
      simpa only [add_sub_cancel_right] using hsub
    refine ⟨k, _, f.divX, h₀, fun i ↦ ?_⟩
    have hi := congrArg (aeval (x i)) (X_mul_divX_add f)
    rw [map_add, map_mul, aeval_X, aeval_C] at hi
    rw [hi]; exact he i

lemma recover (q : Ideal A) [hq : q.IsPrime] {a : B} (ha : IsIntegral A a)
    (g : ι → B →ₐ[A] R) (y : ι → R) (hy : ∀ i, y i ^ 2 = g i a) :
    ∃ s : A, ∃ Q : A[X], s ∉ q ∧ ∀ i,
      algebraMap A R s * y i + y i ^ 3 * aeval (g i a) Q ∈ (q.map (algebraMap A R)).radical := by
  obtain ⟨f, hf, he⟩ := ha
  have h : f.coeff f.natDegree ∉ q := by rw [hf.coeff_natDegree]; exact hq.one_notMem
  obtain ⟨m, s, Q, hs, hQ⟩ := separate q (fun i ↦ g i a) f.natDegree f 0 h (fun i ↦ by
    rw [aeval_algHom_apply, aeval_def, he, map_zero, mul_zero]; exact Ideal.zero_mem _)
  refine ⟨s, Q, hs, fun i ↦ ?_⟩
  let u := g i a * aeval (g i a) Q + algebraMap A R s
  have hi : (y i ^ 2) ^ m * u ∈ q.map (algebraMap A R) := by rw [hy]; exact hQ i
  have hu : algebraMap A R s * y i + y i ^ 3 * aeval (g i a) Q = y i * u := by
    unfold u
    rw [← hy i]
    ring
  rw [hu]
  refine ⟨2 * m + 1, ?_⟩
  rw [mul_pow, pow_succ, pow_mul, pow_succ' u,
    show (y i ^ 2) ^ m * y i * (u * u ^ (2 * m)) = (y i * u ^ (2 * m)) * ((y i ^ 2) ^ m * u) by
    ring]
  exact Ideal.mul_mem_left _ _ hi

end ScottishTwenty.SwanAscent
end
