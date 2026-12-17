module
public import LocalPerfectoid.Questions.Q20.TubeEquation
public import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-! # Taking coefficient roots in a tower of modifications -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

local notation "ρ" => Ideal.Quotient.mk

variable (L : Subalgebra M K)
local notation "v" => algebraMap M L π

include hf in
/-- In the target the coefficient map uses inverse Frobenius modulo the parameter. -/
theorem root_coeff :
    ∃ r : M →+* (L ⧸ Ideal.span {v}), ∀ a : M, r (a ^ p) = ρ (Ideal.span {v})
    (algebraMap M L a) := by
  let j := (ρ (Ideal.span {v})).comp (algebraMap M L)
  have hv : j π = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  let l := Ideal.Quotient.lift (Ideal.span {π}) j (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hv, zero_mul])
  let e := RingEquiv.ofBijective (frobeniusModPow p hd) hf
  refine ⟨l.comp (e.symm.toRingHom.comp (ρ (Ideal.span {π ^ p}))), fun a ↦ ?_⟩
  change l (e.symm (ρ (Ideal.span {π ^ p}) (a ^ p))) = _
  rw [← frobeniusModPow_mk hd]
  exact congrArg l (e.symm_apply_apply _)

include hf in
/-- A root of the chosen generator lifts the inverse Frobenius on coefficients
to the entire modification modulo the parameter. -/
theorem root_map {u q : M} (hr : u ^ p ∈ M⁰)
    (h : ∀ a, u ^ p ∣ q ^ p * a → u ^ p ∣ a)
    (hi : Injective (algebraMap M K)) {x : K} (hx : algebraMap M K u * x = algebraMap M K q)
    (hxL : x ∈ L) :
    ∃ r : part M (x ^ p) →+* (L ⧸ Ideal.span {v}),
      (∀ a : M, r (algebraMap M (part M (x ^ p)) (a ^ p)) = ρ (Ideal.span {v}) (algebraMap M L a)) ∧
      r (proj M (x ^ p) X) = ρ (Ideal.span {v}) ⟨x, hxL⟩ := by
  obtain ⟨j, hj⟩ := root_coeff hd hf L
  have hxp : algebraMap M K (u ^ p) * x ^ p = algebraMap M K (q ^ p) := by
    rw [map_pow, ← mul_pow, hx, map_pow]
  let t : L := ⟨x, hxL⟩
  let f := (proj M (x ^ p)).toRingHom
  let g := eval₂RingHom j (ρ (Ideal.span {v}) t)
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    rw [show RingHom.ker f = _ from kernel hr h hi hxp, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    have ht : algebraMap M L u * t = algebraMap M L q := Subtype.ext hx
    rw [rel, map_sub, map_mul, show g (C (u ^ p)) = _ from eval₂_C j _,
      show g X = _ from eval₂_X j _, show g (C (q ^ p)) = _ from eval₂_C j _, hj, hj,
      ← map_mul, ht, sub_self]
  have hs : Surjective f := onto M _
  refine ⟨f.liftOfSurjective hs ⟨g, hker⟩, fun a ↦ ?_,
    (RingHom.liftOfSurjective_comp_apply f hs ⟨g, hker⟩ X).trans (eval₂_X j _)⟩
  rw [← (proj M (x ^ p)).commutes]
  exact (RingHom.liftOfSurjective_comp_apply f hs ⟨g, hker⟩ (C (a ^ p))).trans
    ((eval₂_C j _).trans (hj a))

end ScottishTwenty.Purity.Tube
end
