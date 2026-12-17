module

public import LocalPerfectoid.Questions.Q30.Divisor
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Noetherian prime quotients from scalar sections

A monic relation makes the polynomial coordinate integral modulo the
prime. If every residue class has some positive power in the polynomial
image, the entire quotient is integral over the scalars. Each nonzero
ideal then contains a nonzero scalar image, allowing finite generation
to be checked in a scalar section of the ambient ring.
-/

public section
namespace ScottishThirty.QuadraticFactor
open Polynomial

variable {A S : Type*} [CommRing A] [CommRing S]

/-- Only integrality of the prime quotient is needed. -/
theorem noetherian_prime_of_integral (u : S →+* A) (I : Ideal A) [I.IsPrime]
    (hs : ∀ c : S, c ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {u c}))
    (hi : ((Ideal.Quotient.mk I).comp u).IsIntegral) : IsNoetherianRing (A ⧸ I) := by
  let q := Ideal.Quotient.mk I
  let := (q.comp u).toAlgebra
  have : Algebra.IsIntegral S (A ⧸ I) := ⟨hi⟩
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  by_cases hj : J = ⊥
  · rw [hj]
    exact Submodule.fg_bot
  have hlt : (⊥ : Ideal (A ⧸ I)).under S < J.under S :=
    Ideal.IsIntegral.under_lt_under (bot_lt_iff_ne_bot.mpr hj)
  obtain ⟨c,hc,hne⟩ := exists_mem_notMem_of_lt hlt
  have hc0 : c ≠ 0 := fun he ↦ hne (he.symm ▸ Ideal.zero_mem _)
  have hm : u c ∈ J.comap q := (Ideal.mem_under S J).mp hc
  have hfg := (Deformation.fg_of_scalar hm (hs c hc0)).map q
  rwa [Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective] at hfg

/-- The positive exponent may vary with the element. -/
theorem integral_of_polynomial_powers (k : S[X] →+* A)
    {P : S[X]} (hm : P.Monic) (hp : k P = 0)
    (hr : ∀ x : A, ∃ (n : ℕ) (f : S[X]), 0 < n ∧ x ^ n = k f) :
    (k.comp C).IsIntegral := by
  let := (k.comp C).toAlgebra
  have he : (aeval (k X) : S[X] →ₐ[S] A).toRingHom = k :=
    Polynomial.ringHom_ext (fun a ↦ aeval_C _ a) (aeval_X _)
  have hx : IsIntegral S (k X) :=
    ⟨P, hm, (DFunLike.congr_fun he P).trans hp⟩
  have hc (a : S) : IsIntegral S (k (C a)) := isIntegral_algebraMap
  have hf (f : S[X]) : IsIntegral S (k f) := by
    induction f using Polynomial.induction_on with
    | C a => exact hc a
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | monomial n a _ =>
      rw [map_mul,map_pow]
      exact (hc a).mul (hx.pow _)
  intro x
  obtain ⟨n,f,hn,heq⟩ := hr x
  exact IsIntegral.of_pow hn (heq.symm ▸ hf f)

theorem noetherian_prime_of_powers (j : S[X] →+* A) (I : Ideal A) [I.IsPrime]
    (hs : ∀ c : S, c ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {j (C c)}))
    {P : S[X]} (hm : P.Monic) (hp : j P ∈ I)
    (hr : ∀ x : A, ∃ (n : ℕ) (f : S[X]), 0 < n ∧ x ^ n - j f ∈ I) :
    IsNoetherianRing (A ⧸ I) := by
  apply noetherian_prime_of_integral (j.comp C) I hs
  apply integral_of_polynomial_powers ((Ideal.Quotient.mk I).comp j) hm
    (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n,f,hn,hy⟩ := hr y
  refine ⟨n,f,hn,?_⟩
  rw [← map_pow,RingHom.comp_apply]
  exact Ideal.Quotient.eq.mpr hy

/-- The square condition used for a factor of the central polynomial. -/
theorem noetherian_prime (j : S[X] →+* A) (I : Ideal A) [I.IsPrime]
    (hs : ∀ c : S, c ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {j (C c)}))
    {P : S[X]} (hm : P.Monic) (hp : j P ∈ I)
    (hr : ∀ x : A, ∃ f : S[X], x ^ 2 - j f ∈ I) : IsNoetherianRing (A ⧸ I) := by
  apply noetherian_prime_of_powers j I hs hm hp
  intro x
  obtain ⟨f,hf⟩ := hr x
  exact ⟨2,f,by decide,hf⟩

end ScottishThirty.QuadraticFactor
