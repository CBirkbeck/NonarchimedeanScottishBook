module

public import LocalPerfectoid.Shared.TameTrans

@[expose] public section

/-!
# An element outside the algebraic closure of the completed tame field

The partial sums are purely inseparable of increasing exponent. At level r
the leading omitted term, raised to p^r and divided by a power of t, has
the norm of a p-th root of t. This excludes every finite inseparability
exponent for the limit.
-/

open Filter Topology

namespace ScottishBookTame

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

theorem escape (p : ℕ) [Fact p.Prime] [CharP K p] (t : K) (s : ℕ → K)
    (hzero : s 0 = t)
    (hs : ∀ n, (s (n + 1) - s n) ^ (p ^ (n + 1)) = t ^ (4 ^ (n + 1) * p ^ (n + 1) + 1))
    (ht : 0 < ‖t‖) (x : K) (hlim : Tendsto s atTop (𝓝 x))
    (hn : ∀ n, ‖x - s n‖ = ‖s (n + 1) - s n‖)
    (E : Subfield K) (htE : t ∈ E) (hc : IsClosed (E : Set K))
    (hE : ∀ z ∈ E, ‖z‖ ^ p ≠ ‖t‖) : ¬ IsAlgebraic E x := by
  have hp : ∀ n : ℕ, s n ^ (p ^ n) ∈ E := by
    intro n
    induction n with
    | zero => simpa [hzero] using htE
    | succ n ih =>
      have h := hs n
      rw [sub_pow_char_pow] at h
      rw [eq_add_of_sub_eq h]
      apply E.add_mem (E.pow_mem htE _)
      rw [pow_succ, pow_mul]
      exact E.pow_mem ih _
  intro ha
  obtain ⟨r, hr⟩ := limit_pure p E hc x s hlim hp ha
  let m := 4 ^ (r + 1) * p ^ r
  have hz : (x - s r) ^ (p ^ r) / t ^ m ∈ E := by
    rw [sub_pow_char_pow]
    exact E.div_mem (E.sub_mem hr (hp r)) (E.pow_mem htE _)
  apply hE _ hz
  rw [norm_div, norm_pow, hn, div_pow, ← pow_mul, ← pow_succ, ← norm_pow, hs r,
    norm_pow, norm_pow, ← pow_mul]
  have hm : 4 ^ (r + 1) * p ^ (r + 1) = m * p := by
    rw [pow_succ p r, ← mul_assoc]
  rw [hm, pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]

end ScottishBookTame
