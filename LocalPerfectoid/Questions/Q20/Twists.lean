module
public import LocalPerfectoid.Questions.Q20.Coefficient
public import LocalPerfectoid.Questions.Q20.Projection
import Mathlib.Tactic.Ring

/-! # Explicit bound for a projected product on the Kummer fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset
open scoped Classical

variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
    [Algebra S B] {K : Type*} [NormedField K] {p n s : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {δ : Type*} [Fintype δ]

/-- Expand the d-th power of the projection by independently indexing
each term. Every inner sum folds at the same level, with no factor of
the number of summands. -/
theorem projected_product {L : Type*} [CommRing L] (Z : Roots p K) (v U : B)
    (hu : U ^ (p ^ s) * v = 1) (φ : L →+* B) (C : δ → K → L) (w : δ → B) (A : K → B)
    (hA : ∀ y ∈ H K p s, A y = ∑ i, w i * (φ (C i y) * U ^ (Z.code s y))) :
    tuples (H K p s) (ι := ι) (Z.weight v) A =
      ∑ q : ι → δ, (∏ i, w (q i)) *
        ∑ z ∈ H K p s, φ (over p s (fun i ↦ C (q i)) z) * U ^ (Z.code s z) := by
  simp_rw [← fold_identity Z _ φ U v hu]
  unfold tuples
  have he (t : ι → ↥(H K p s)) :
      (∏ i, A (t i)) * Z.weight v (fun i ↦ (t i : K)) =
      ∑ q : ι → δ, (∏ i, w (q i)) *
        ((∏ i, φ (C (q i) (t i)) * U ^ (Z.code s (t i))) * Z.weight v (fun i ↦ (t i : K))) := by
    rw [prod_congr rfl (g := fun i ↦ ∑ l, w l * (φ (C l (t i)) * U ^ (Z.code s (t i))))
      (fun i _ ↦ hA _ (t i).property), Fintype.prod_sum, sum_mul]
    apply sum_congr
    · congr 1
    intro q _
    rw [prod_mul_distrib, mul_assoc]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ (mul_sum _ _ _).symm

omit [Fact p.Prime] in
theorem IntegralBound.reflect [Algebra S R] [Algebra R B] [IsScalarTower S R B]
    (h : Function.Injective (algebraMap R B)) (hu : IsUnit (p : R)) {x : R}
    (hx : IntegralBound S p n (algebraMap R B x)) : IntegralBound S p n x := by
  obtain ⟨y, hy⟩ := (hu.pow n).dvd (a := x)
  obtain ⟨b, hb, he⟩ := hx
  refine ⟨y, IsIntegral.tower_bot h ?_, hy⟩
  have hm := (hu.pow n).map (algebraMap R B)
  rw [hy, map_mul, ← map_natCast (algebraMap R B), ← map_pow] at he
  rwa [hm.mul_left_cancel he]

omit [Fact p.Prime] [NormedField K] in
theorem tuples_map (T : Finset K) (w : (ι → K) → R) (A : K → R) (ρ : R →+* B) :
    ρ (tuples T w A) = tuples T (fun t ↦ ρ (w t)) (fun z ↦ ρ (A z)) := by
  simp only [tuples, map_sum, map_mul, map_prod]

omit [Fact p.Prime] in
theorem weighted_sum {I : Type*} (s : Finset I) (w c : I → B)
    (hw : ∀ i ∈ s, IsIntegral S (w i)) (hc : ∀ i ∈ s, IntegralBound S p n (c i)) :
    IntegralBound S p n (∑ i ∈ s, w i * c i) := by
  apply IntegralBound.sum
  intro i hi
  rw [mul_comm]
  exact (hc i hi).mul (hw i hi)

variable {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p} {ξ : PadicAlgCl p}
    (h : Approximation p ξ N a)

include h in
theorem Approximation.projected (Z : Roots p (PadicAlgCl p))
    (j n : ℕ) (hn : (n : ℝ) ≤ (degree p * speed p - 1) * N j - 2 * degree p)
    (u v : B) (hu : IsIntegral S u) (he : u ^ (p ^ (N j)) * v = 1)
    (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ r, E.subtype (i r) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom r))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ r, φ (i r) = algebraMap S B (ψ r))
    (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : δ → ℕ)
    (C : δ → PadicAlgCl p → E)
    (hC : ∀ l y, E.subtype (C l y) = twist (a j) (σ l).toAlgHom.toRingHom (t l) y)
    (w : δ → B) (hw : ∀ l, IsIntegral S (w l)) (A : PadicAlgCl p → B)
    (hA : ∀ y ∈ H (PadicAlgCl p) p (N j), A y = ∑ l, w l * (φ (C l y) * u ^ (Z.code (N j) y))) :
    IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
      (ι := Fin (degree p)) (Z.weight v) A) := by
  rw [projected_product Z v u he φ C w A hA]
  apply weighted_sum
  · exact fun q _ ↦ (integralClosure S B).prod_mem fun r _ ↦ hw (q r)
  intro q _
  apply IntegralBound.sum
  intro z hz
  apply IntegralBound.mul _ (hu.pow _)
  apply coefficient_bound E i hi ψ φ hc
  rw [over_coe]
  simp only [hC]
  exact (h.product j (fun r ↦ σ (q r)) (fun r ↦ t (q r)) z hz).mono hn

end ScottishTwenty.Fourier
end
