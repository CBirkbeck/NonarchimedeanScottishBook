module
public import LocalPerfectoid.Questions.Q20.Carries
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith

/-! # Passing the cyclotomic valuation bounds to any mixed characteristic fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]

/-- The integral scalar map, including when p is a zero divisor. -/
def constants (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [IsAdicComplete (Ideal.span {(p : S)}) S] : ℤ_[p] →+* S := by
  let I := Ideal.span {(p : S)}
  have hc (n : ℕ) : ringChar (S ⧸ I ^ n) ∣ p ^ n := by
    apply ringChar.dvd
    rw [← map_natCast (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  let f (n : ℕ) := ZMod.castHom (hc n) (S ⧸ I ^ n)
  apply IsAdicComplete.liftRingHom I (fun n ↦ (f n).comp (PadicInt.toZModPow n))
  intro m n h
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  exact Subsingleton.elim _ _

variable (E : Subfield (PadicAlgCl p)) (j : ℤ_[p] →+* E)
    (hj : ∀ a, E.subtype (j a) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom a))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ a, φ (j a) = algebraMap S B (ψ a))

include hj hc in
theorem integral_coefficient (x : E) (hx : ‖E.subtype x‖ ≤ 1) :
    IsIntegral S (φ x) := by
  let P := minpoly ℚ_[p] (E.subtype x)
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hP : P ∈ lifts PadicInt.Coe.ringHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have h : spectralValue P ≤ 1 := hx
    exact ⟨Padic.lift _ ((spectralValue_le_one_iff hm).mp h n), rfl⟩
  obtain ⟨Q, hQ, _, hq⟩ := lifts_and_natDegree_eq_and_monic hP hm
  have hj' : E.subtype.comp j =
      (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom := RingHom.ext hj
  have hz : Q.eval₂ j x = 0 := by
    apply E.subtype_injective
    rw [hom_eval₂, hj', ← eval₂_map, hQ, map_zero]
    exact minpoly.aeval _ _
  refine ⟨Q.map ψ, hq.map _, ?_⟩
  rw [eval₂_map, show (algebraMap S B).comp ψ = φ.comp j from RingHom.ext (fun a ↦ (hc a).symm),
      ← hom_eval₂, hz, map_zero]

include hj hc in
theorem coefficient_bound (x : E) (n : ℕ) (hx : High p (E.subtype x) n) :
    IntegralBound S p n (φ x) := by
  by_cases hz : E.subtype x = 0
  · have h : x = 0 := E.subtype_injective (by rw [hz, map_zero])
    exact ⟨0, isIntegral_zero, by rw [h, map_zero, mul_zero]⟩
  have hn : (p : PadicAlgCl p) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ppos.ne')
  have h : ‖E.subtype (x / (p : E) ^ n)‖ ≤ 1 := by
    rw [map_div₀, map_pow, map_natCast, norm_div, div_le_one (norm_pos_iff.mpr hn)]
    by_contra! h'
    have hlt := Real.strictAntiOn_logb_of_base_lt_one (norm_p_pos (p := p) (K := PadicAlgCl p))
      small (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hz) h'
    change v p (E.subtype x) < v p ((p : PadicAlgCl p) ^ n) at hlt
    rw [v_pow, v_p small, mul_one] at hlt
    exact hlt.not_ge (hx.resolve_left hz)
  refine ⟨_, integral_coefficient E j hj ψ φ hc _ h, ?_⟩
  rw [← map_natCast φ, ← map_pow, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero _
    (Nat.cast_ne_zero.mpr ppos.ne'))]

end ScottishTwenty.Fourier
end
