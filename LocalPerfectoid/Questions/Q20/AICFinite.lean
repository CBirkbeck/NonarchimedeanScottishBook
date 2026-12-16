module

public import LocalPerfectoid.Questions.Q20.TwentyImproved
public import Mathlib.RingTheory.Unramified.Locus

/-!
# Finiteness after localization at a prime of the extension

Over an absolutely integrally closed base, the localization of a finite algebra
at any prime is finite over the localization at its contraction. We prove this
directly from split equations, without a henselian decomposition.
-/

@[expose] public section

noncomputable section

namespace ScottishTwenty.Ordinary

open TauCeti Function TensorProduct

/-- A split relation for `x` in an overring. Any factor whose centre is
a nonunit can be cancelled in that overring. -/
private theorem unit_of_split {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι]
    (φ : R →+* S) (hi : Injective φ) (x : R) (a : ι → R)
    (hp : ∏ i, (φ x - φ (a i)) = 0)
    (hu : ∀ i, IsUnit (a i) ∨ IsUnit (φ x - φ (a i))) : IsUnit x := by
  classical
  by_contra hx
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx
  have hd (s : Finset ι) (z : R) (hz : z ∉ m) :
      φ z * ∏ i ∈ s, (φ x - φ (a i)) ≠ 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      rw [Finset.prod_empty, mul_one, ← map_zero φ, ne_eq, hi.eq_iff]
      exact fun he ↦ hz (he ▸ m.zero_mem)
    | @insert i s his ih =>
      rw [Finset.prod_insert his]
      rcases hu i with h | h
      · have hne : x - a i ∉ m := by
          intro he
          have ha : a i ∈ m := by simpa using m.sub_mem hxm he
          exact hm.ne_top (m.eq_top_of_isUnit_mem ha h)
        rw [← mul_assoc, ← map_sub, ← map_mul]
        exact ih _ (hm.isPrime.mul_notMem hz hne)
      · rw [mul_left_comm, ne_eq, h.mul_right_eq_zero]
        exact ih _ hz
  exact hd Finset.univ 1 ((m.ne_top_iff_one).mp hm.ne_top) (by rw [hp, mul_zero])

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsAbsolutelyIntegrallyClosed A] [Module.Finite A B]

set_option maxHeartbeats 800000 in
/-- Each factor of `B` localized at a prime is finite over the corresponding
localization of the absolutely integrally closed base. -/
theorem finite_at_prime (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    [q.LiesOver p] :
    letI := Localization.AtPrime.algebraOfLiesOver p q
    Module.Finite (Localization.AtPrime p) (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let u : R ⊗[A] B →ₐ[R] S := Algebra.TensorProduct.lift (Algebra.ofId R S)
    (IsScalarTower.toAlgHom A B S) (fun _ _ ↦ Commute.all _ _)
  let P := u.range
  let φ := P.val.toRingHom
  have hP (b : B) : algebraMap B S b ∈ P := by
    refine ⟨(1 : R) ⊗ₜ[A] b, ?_⟩
    change u ((1 : R) ⊗ₜ[A] b) = _
    unfold u
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  refine Module.Finite.of_surjective u.toLinearMap ?_
  intro y
  change y ∈ P
  obtain ⟨⟨b,t⟩,he⟩ := IsLocalization.surj q.primeCompl y
  change y * algebraMap B S t = algebraMap B S b at he
  let x : P := ⟨algebraMap B S t, hP t⟩
  obtain ⟨n,a,h⟩ := Split.split_integral (t : B) (Algebra.IsIntegral.isIntegral (R := A) _)
  let c (i : Fin n) := algebraMap R P (algebraMap A R (a i))
  have hc (i) : φ x - φ (c i) = algebraMap B S (t - algebraMap A B (a i)) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply A B S,
      IsScalarTower.algebraMap_apply A R S]
    rfl
  have hv : IsUnit x := by
    apply unit_of_split φ (fun _ _ he ↦ Subtype.ext he) x c
    · simp only [hc, ← map_prod, h, map_zero]
    · intro i
      by_cases hai : a i ∈ p
      · right
        have ht : (t : B) - algebraMap A B (a i) ∉ q := by
          intro hu
          exact t.property (by simpa using q.add_mem hu ((q.mem_of_liesOver p _).mp hai))
        rw [hc]
        exact IsLocalization.map_units S (⟨_,ht⟩ : q.primeCompl)
      · left
        exact (IsLocalization.map_units R (⟨_,hai⟩ : p.primeCompl)).map (algebraMap R P)
  obtain ⟨v, hv⟩ := hv.exists_right_inv
  have hv' : algebraMap B S t * φ v = 1 := by
    change φ x * φ v = 1
    rw [← map_mul, hv, map_one]
  have hy : y = algebraMap B S b * φ v := by rw [← he, mul_assoc, hv', mul_one]
  rw [hy]
  exact P.mul_mem (hP b) v.property

end ScottishTwenty.Ordinary

end
