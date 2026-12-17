module

public import LocalPerfectoid.Questions.Q20.Polarization
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

/-! # Integer multiples over invariant fibres -/

@[expose] public section
namespace ScottishTwenty.Ordinary
open Polynomial

variable {A P : Type*} [CommRing A] [CommRing P] [Algebra A P]
    (G : Type*) [Group G] [Fintype G] [MulSemiringAction G P] [SMulCommClass G A P]
    [Algebra.IsInvariant A P G]
    (hi : Function.Injective (algebraMap A P)) (q : Ideal A) [q.IsPrime]

include hi

theorem orbit_power {x : P} (hx : x ∈ (q.map (algebraMap A P)).radical) :
    x ^ Fintype.card G ∈ q.map (algebraMap A P) := by
  have := Algebra.IsInvariant.isIntegral A P G
  let a := algebraMap A P
  have hb : Ideal.under A (⊥ : Ideal P) ≤ q := by
    intro u hu
    have hz : a u = 0 := hu
    have := hi (hz.trans (map_zero a).symm)
    rw [this]
    exact q.zero_mem
  obtain ⟨Q, _, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q _ hb
  have hact (g : G) : Ideal.Quotient.mk Q (g • x) = 0 := by
    let σ := MulSemiringAction.toRingHom G P g
    have h1 : q.map a ≤ Q.comap σ := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro u hu
      change g • algebraMap A P u ∈ Q
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one, ← Algebra.algebraMap_eq_smul_one]
      exact show u ∈ Q.under A from hQ'.symm ▸ hu
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.comap_isPrime Q σ).isRadical (Ideal.radical_mono h1 hx)
  let F := MulSemiringAction.charpoly G x
  let n := Fintype.card G
  have hzero : (F - X ^ n).map (Ideal.Quotient.mk Q) = 0 := by
    simp only [F, n, Polynomial.map_sub, Polynomial.map_pow, map_X,
      MulSemiringAction.charpoly_eq, Polynomial.map_prod, map_C, hact]
    simp
  let I := q.map a
  have hI : (F - X ^ n).map (Ideal.Quotient.mk I) = 0 := by
    ext j
    rw [coeff_map, coeff_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hj (g : G) : g • (F - X ^ n).coeff j = (F - X ^ n).coeff j := by
      rw [coeff_sub, smul_sub, MulSemiringAction.smul_coeff_charpoly, coeff_X_pow]
      split <;> simp [F]
    obtain ⟨u, hu⟩ := Algebra.IsInvariant.isInvariant (A := A) _ hj
    rw [← hu]
    apply Ideal.mem_map_of_mem
    rw [← hQ']
    change a u ∈ Q
    rw [show a u = _ from hu]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← coeff_map, hzero, coeff_zero]
  have h := congrArg (Polynomial.eval (Ideal.Quotient.mk I x)) hI
  rw [eval_map_apply, eval_sub, MulSemiringAction.eval_charpoly, eval_pow, eval_X,
    zero_sub, map_neg, eval_zero, neg_eq_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

include G in
theorem orbit_torsion (hP : ∀ J : Ideal P, J.IsRadical → J * J = J) :
    (q.map (algebraMap A P)).radical ≤ intSat (q.map (algebraMap A P)) :=
  polarize (hP _ (Ideal.radical_isRadical _)) (Fintype.card G) (fun _ hx ↦ orbit_power G hi q hx)

end ScottishTwenty.Ordinary
