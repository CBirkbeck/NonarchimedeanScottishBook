module

public import LocalPerfectoid.Questions.Q25.PowerDomain
public import Mathlib.GroupTheory.OrderOfElement
public import LocalPerfectoid.Questions.Q25.Criterion

/-! # Fixing the minimal components of an affinoid dynamical system -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)

include hi in
theorem fixes [IsNoetherianRing A] :
    ∃ k : ℕ, 0 < k ∧ ∀ j : minimalPrimes A, ∀ x, (f ^ k) x ∈ j.val ↔ x ∈ j.val := by
  classical
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  obtain ⟨τ, hτ⟩ := Generic.permutation f.toRingHom hi
  let u : Equiv.Perm (minimalPrimes A) := τ
  have he (k : ℕ) (j : minimalPrimes A) (x : A) :
      (f ^ k) x ∈ j.val ↔ x ∈ ((u ^ k) j).val := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ]
      change (f ^ k) x ∈ j.val.comap f.toRingHom ↔ x ∈ ((u ^ k) (τ j)).val
      rw [← hτ]
      exact ih _
  refine ⟨orderOf u, orderOf_pos u, fun j x ↦ ?_⟩
  rw [he, pow_orderOf_eq_one]
  rfl

variable (J : Ideal A) (hJ : ∀ x, f x ∈ J ↔ x ∈ J)

def component : (A ⧸ J) →ₐ[K] (A ⧸ J) :=
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ K J).comp f)
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((hJ a).mpr ha))

theorem component_mk (a : A) :
    component f J hJ (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J (f a) := rfl

theorem component_injective : Injective (component f J hJ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [component_mk, Ideal.Quotient.eq_zero_iff_mem, hJ] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

include hf in
theorem component_finite : (component f J hJ).Finite :=
  AlgHom.Finite.of_comp_finite (f := Ideal.Quotient.mkₐ K J)
    ((AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)).comp hf)

theorem component_iterate (m : ℕ) (a : A) :
    (component f J hJ ^ m) (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J ((f ^ m) a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact (congrArg (component f J hJ) ih).trans (component_mk _ _ _ _)

end ScottishTwentyFive.Eventual.EqualChar
end
