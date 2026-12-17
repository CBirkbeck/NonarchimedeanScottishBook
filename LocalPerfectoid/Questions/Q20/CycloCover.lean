module
public import LocalPerfectoid.Questions.Q20.CycloPermute
public import LocalPerfectoid.Questions.Q20.Kummer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A tame perfectoid cyclotomic cover without regularity of p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical.Cyclotomic
open Polynomial Finset Cyclo

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A]

open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

private lemma geom :
    ∃ c : ℤ[X], ∑ i ∈ range p, (1 + (X : ℤ[X])) ^ i =
      X ^ (p - 1) + (p : ℤ[X]) * (1 + X * c) := by
  obtain ⟨c, hc⟩ := Kummer.binomial hp.out 1 (X : ℤ[X])
  simp only [one_pow] at hc
  refine ⟨c, ?_⟩
  apply mul_right_cancel₀ (show (X : ℤ[X]) ≠ 0 from X_ne_zero)
  have h := geom_sum_mul (1 + (X : ℤ[X])) p
  rw [add_sub_cancel_left] at h
  rw [h, hc, add_mul, ← pow_succ X, Nat.sub_add_cancel hp.out.pos]
  ring

theorem period {S : Type} [CommRing S] [IsIntegralPerfectoid p S] (ξ : S)
    (hξ : ∑ i ∈ range p, ξ ^ i = 0) : Associated ((1 - ξ) ^ (p - 1)) (p : S) := by
  obtain ⟨c, hc⟩ := geom p
  let t := ξ - 1
  have he := congrArg (aeval t) hc
  simp only [map_sum, map_add, map_mul, map_pow, map_one, map_natCast, aeval_X,
    show 1 + t = ξ by dsimp [t]; ring, hξ] at he
  have h : (p : S) * (-(1 + t * aeval t c)) = t ^ (p - 1) := by
    linear_combination he
  have hj : t ∈ (⊥ : Ideal S).jacobson := by
    apply Ideal.isRadical_jacobson _
    refine ⟨p - 1, ?_⟩
    rw [Ideal.jacobson_bot]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : S)})
      (Ideal.mem_span_singleton.mpr ⟨_, h.symm⟩)
  have hu : IsUnit (1 + t * aeval t c) := by
    rw [add_comm]
    rw [Ideal.jacobson_bot] at hj
    exact Ring.mem_jacobson_iff.mp hj _
  have ht : Associated (t ^ (p - 1)) (p : S) := Associated.symm ⟨hu.neg.unit, h⟩
  rw [← neg_sub ξ]
  exact (Associated.pow_pow (show Associated (-t) t from ⟨(-1 : Sˣ), by simp⟩)).trans ht

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem unit_card : IsUnit (Nat.card (ZMod p)ˣ : A) := by
  have : IsIntegralPerfectoid p (powerBoundedSubring A) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out,
    ← map_natCast (algebraMap (powerBoundedSubring A) A)]
  exact (Tame.unit_order (S := powerBoundedSubring A) (by have := hp.out.one_lt; omega)
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by have := hp.out.one_lt; omega) (by have := hp.out.one_lt; omega))).symm).map _

theorem cover [Nontrivial A] :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction (ZMod p)ˣ P)
      (_ : ContinuousConstSMul (ZMod p)ˣ P) (_ : SMulCommClass (ZMod p)ˣ A P)
      (_ : Algebra.IsInvariant A P (ZMod p)ˣ), IsEmbedding (algebraMap A P) ∧
      ∃ ξ : powerBoundedSubring P, ξ ^ p = 1 ∧
        Associated ((1 - ξ) ^ (p - 1)) (p : powerBoundedSubring P) ∧ ∑ i ∈ range p, ξ ^ i = 0 := by
  obtain ⟨act, comm, hinv⟩ := action_exists p (A := A)
  have := Cyclo.finite p A
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ :=
    Solvable.target_order (p := p) (ZMod p)ˣ (unit_card p) (Cyclo.injective p A)
  have hz : (ρ (root p A)) ^ p = 1 := by rw [← map_pow, Cyclo.pow, map_one]
  have ht : ρ (root p A) ∈ powerBoundedSubring P :=
    mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral
      (IsIntegral.of_pow hp.out.pos (hz.symm ▸ isIntegral_one)))
  let ξ : powerBoundedSubring P := ⟨_, ht⟩
  have hg : ∑ i ∈ range p, ξ ^ i = 0 := by
    apply Subtype.ext
    change (algebraMap (powerBoundedSubring P) P) (∑ i ∈ range p, ξ ^ i) = (0 : P)
    rw [map_sum]
    simpa only [map_pow, show algebraMap (powerBoundedSubring P) P ξ = ρ (root p A) from rfl,
      map_sum, map_zero] using congrArg ρ (sum_zero p A)
  have : IsIntegralPerfectoid p (powerBoundedSubring P) :=
    (isRingOfIntegralElements_powerBoundedSubring P).isIntegralPerfectoid
  exact ⟨P, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, _, inferInstance, inferInstance, inferInstance, he, ξ, Subtype.ext hz,
    period p ξ hg, hg⟩

end ScottishTwenty.Vertical.Cyclotomic
end
