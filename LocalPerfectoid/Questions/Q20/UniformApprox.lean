module
public import LocalPerfectoid.Questions.Q20.Weighted
public import LocalPerfectoid.Questions.Q20.Matrix
import LocalPerfectoid.Questions.Q20.Scalar
import Mathlib.Tactic.Ring

/-! # A uniform one-equation approximation for every integral perfectoid ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset TauCeti.Perfectoid Kummer Kummer.Node

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [IsIntegralPerfectoid p S]

theorem invert_degree (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S] [IsIntegralPerfectoid p S] :
    ∃ κ : S, κ * ((p : S) - 1) = 1 := by
  have h : IsUnit (1 - (p : S)) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [sub_right_comm, sub_self, zero_sub]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : S)})
      ((Ideal.span {(p : S)}).neg_mem (Ideal.mem_span_singleton_self _))
  have h' : IsUnit ((p : S) - 1) := by simpa only [neg_sub] using h.neg
  exact ⟨(h'.unit⁻¹).val, h'.val_inv_mul⟩

/-- Retractions at every positive level, obtained by independently
projecting the Kummer monomial and the cyclotomic coefficient. The
resulting matrix is fixed once and for all, before choosing the level. -/
theorem trace_formula_at (cut : ℕ) (D : Data p S) (R : Type u) [CommRing R] [Nontrivial R]
    [Algebra S R]
    [IsLocalization.Away (p : S) R] (Z : Roots p (PadicAlgCl p)) (x : Sˣ) :
    ∃ T : PadicAlgCl p → PadicAlgCl p → R, TraceFormulaAt cut D Z x.val T := by
  have hR : IsUnit (p : R) := by
    rw [← map_natCast (algebraMap S R)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨α, hα⟩ := rational_constants (S := S) hR
  obtain ⟨κ, hκ⟩ := invert_degree p S
  let N := basic D hR x cut
  let M := cyclo D hR κ cut
  refine ⟨fun y z ↦ N.monomialTable Z y * M.scalarTable Z α z, ?_⟩
  rintro (_ | n) hn
  · omega
  obtain ⟨B, _, ρ, φ, U, hρ, hU, hφ⟩ := common_algebra α x (n + 1)
  let := ρ.toAlgebra
  let := (ρ.comp (algebraMap S R)).toAlgebra
  have hbase : ∀ a, ρ (algebraMap S R a) = algebraMap S B a := fun _ ↦ rfl
  have h₁ := split_basic (cut := cut) (D := D) hR ρ hbase φ Z x n U hU
  have h₂ := split_scalar (cut := cut) (D := D) hR κ hκ ρ hbase φ Z n
  obtain ⟨δ, _, k, w, hw, hs, hF⟩ := h₁.expandMonomial
  obtain ⟨ε, _, σ, v, hv, ht, hG⟩ := h₂.expandScalar hφ
  refine ⟨B, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq
    (fun a ↦ (hbase a).symm), hρ, U, constants p S, φ, δ × ε, inferInstance,
    fun t ↦ σ t.2, fun t ↦ k t.1, fun t ↦ w t.1 * v t.2, hU, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [hφ, hα, hbase]
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ht, mul_one, hs]
  · exact fun t ↦ (hw t.1).product_bound (hv t.2)
  · intro y hy z hz
    change ρ (N.monomialTable Z y * M.scalarTable Z α z) = _
    rw [map_mul, hF y hy, hG z hz, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul]
    ring

theorem trace_formula (D : Data p S) (R : Type u) [CommRing R] [Nontrivial R] [Algebra S R]
    [IsLocalization.Away (p : S) R] (Z : Roots p (PadicAlgCl p)) (x : Sˣ) :
    ∃ T : PadicAlgCl p → PadicAlgCl p → R, TraceFormula D Z x.val T := by
  exact trace_formula_at 3 D R Z x

/-- The approximation constants are independent of S, x and z. This
includes mixed characteristic, characteristic p, and p-torsion. -/
theorem uniform_approximation (p : ℕ) [hp : Fact p.Prime] {S : Type u} [CommRing S]
    [IsIntegralPerfectoid p S] (x z : S) :
    ∃ h : S, x ^ p + p * z ∣ h ^ (p ^ 5 * (degree p + 2) + degree p) ∧ (p : S) ∣ (h - x) ^
    (p ^ 4) := by
  let R := Localization.Away (p : S)
  rcases subsingleton_or_nontrivial R with h | h
  · have := IsIntegralPerfectoid.isReduced p (A := S)
    have he : (p : S) = 0 := by
      simpa only [mul_one] using Collision.away_kernel (p := p) (R := R) (1 : S)
        (Subsingleton.elim _ _)
    refine ⟨x, ?_, ?_⟩
    · rw [he, zero_mul, add_zero]
      apply pow_dvd_pow
      exact (Nat.le_self_pow (by decide) p).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
        (Nat.le_add_right _ _))
    · rw [sub_self, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
      exact dvd_zero _
  · obtain ⟨D⟩ := data_of_integral p S
    obtain ⟨ξ, hξ⟩ := primitive_one p
    obtain ⟨Z, hZ⟩ := roots_exists ξ hξ
    obtain ⟨T, hT⟩ := trace_formula D R Z (unit_parameter D (x ^ p + p * z)).unit
    exact of_trace_formula D Z hξ hZ x z T hT

theorem algebraic_approximation (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S]
    [IsIntegralPerfectoid p S] : Collision.AlgebraicApproximation p S := by
  refine ⟨4, fun x z ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := uniform_approximation p x z
  exact ⟨y, ⟨_, hy⟩, he⟩

end ScottishTwenty.Fourier
end
