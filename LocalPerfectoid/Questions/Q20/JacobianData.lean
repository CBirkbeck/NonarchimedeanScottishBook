module

public import LocalPerfectoid.Questions.Q20.JacobianRelations
public import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.Ring

/-! # Diagonal tensor from a square Jacobian system

Take divided differences in the tensor square of the polynomial quotient.
Their matrix is the identity after multiplication and evaluation in the
target. Nakayama's lemma then yields a diagonal tensor without any flatness
hypothesis on the target.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open MvPolynomial TensorProduct
variable {A B T ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing T] [Algebra A T] [Fintype ι]

private lemma differences (u v : MvPolynomial ι A →ₐ[A] T)
    (θ : T →ₐ[A] B) (g : MvPolynomial ι A →ₐ[A] B)
    (hu : ∀ p, θ (u p) = g p) (hv : ∀ p, θ (v p) = g p)
    (p : MvPolynomial ι A) :
    ∃ c : ι → T, u p - v p = ∑ j, c j * (u (X j) - v (X j)) ∧
      ∀ j, θ (c j) = g (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      simp
    · simp
  | add p q hp hq =>
    obtain ⟨c, hc, hc'⟩ := hp
    obtain ⟨d, hd, hd'⟩ := hq
    refine ⟨fun j ↦ c j + d j, ?_, fun j ↦ ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, ← hc, ← hd, map_add]
      ring
    · simp only [map_add, hc', hd']
  | mul_X p i hp =>
    obtain ⟨c, hc, hc'⟩ := hp
    refine ⟨fun j ↦ u (X i) * c j + if i = j then v p else 0, ?_, fun j ↦ ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← hc,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_mul]
      ring
    · by_cases h : i = j
      · subst j
        simp [hu, hv, hc', mul_comm, add_comm]
      · simp [hu, hc', h, mul_comm]

private lemma annihilator [DecidableEq ι] (u v : MvPolynomial ι A →ₐ[A] T)
    (θ : T →ₐ[A] B) (g : MvPolynomial ι A →ₐ[A] B)
    (hu : ∀ p, θ (u p) = g p) (hv : ∀ p, θ (v p) = g p)
    (F : ι → MvPolynomial ι A)
    (hz : ∀ i, u (F i) = v (F i))
    (hF : ∀ i j, g (pderiv j (F i)) = if i = j then 1 else 0) :
    ∃ e : T, (∀ p, u p * e = v p * e) ∧ θ e = 1 := by
  let Δ (i : ι) := u (X i) - v (X i)
  let J := RingHom.ker θ.toRingHom
  let N := Submodule.span T (Set.range Δ)
  have hN (i) : Δ i ∈ N := Submodule.subset_span (Set.mem_range_self _)
  have hin : N ≤ J • N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, hc'⟩ := differences u v θ g hu hv (F i)
    rw [hz, sub_self] at hc
    have he : Δ i = ∑ j, ((if i = j then 1 else 0 : T) - c j) * Δ j := by
      change 0 = ∑ j, c j * Δ j at hc
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, ← hc,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_zero]
    rw [he]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem_smul (N := N) _ (hN j)
    change θ ((if i = j then 1 else 0 : T) - c j) = 0
    simp [hc', hF, apply_ite θ]
  obtain ⟨e, he, hz'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    J N (Submodule.fg_span (Set.finite_range Δ)) hin
  change θ (e - 1) = 0 at he
  rw [map_sub, map_one, sub_eq_zero] at he
  refine ⟨e, fun p ↦ ?_, he⟩
  apply sub_eq_zero.mp
  rw [← sub_mul, mul_comm]
  apply hz'
  obtain ⟨c, hc, _⟩ := differences u v θ g hu hv p
  rw [hc]
  exact Submodule.sum_mem _ (fun j _ ↦ N.smul_mem _ (hN j))

/-- A square system with pure leading terms and a diagonal tensor giving
the value one after multiplication and passage to the given quotient. -/
theorem jacobian_data (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Algebra.FormallyUnramified A B] :
    ∃ (ι : Type) (_ : Fintype ι) (d : ℕ) (F : ι → MvPolynomial ι A)
      (q : (MvPolynomial ι A ⧸ Ideal.span (Set.range F)) →ₐ[A] B),
      0 < d ∧ (∀ i, (F i - X i ^ d).totalDegree < d) ∧ Function.Surjective q ∧
        let D := MvPolynomial ι A ⧸ Ideal.span (Set.range F)
        ∃ e : D ⊗[A] D, (∀ x : D, (x ⊗ₜ[A] (1 : D)) * e = ((1 : D) ⊗ₜ[A] x) * e) ∧
          q (LinearMap.mul' A D e) = 1 := by
  obtain ⟨n, d, b, F, hd, hb, hdeg, hF, hF'⟩ := jacobian_relations A B
  let I := Ideal.span (Set.range F)
  let D := MvPolynomial (Fin n) A ⧸ I
  let m : MvPolynomial (Fin n) A →ₐ[A] D := Ideal.Quotient.mkₐ A I
  let g : MvPolynomial (Fin n) A →ₐ[A] B := aeval b
  have hI : I ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hF i
  let q : D →ₐ[A] B := Ideal.Quotient.liftₐ I g (fun r hr ↦ hI hr)
  have hq (p) : q (m p) = g p := rfl
  refine ⟨Fin n, inferInstance, d, F, q, hd, hdeg, ?_, ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := hb y
    exact ⟨m p, hq p⟩
  let l : D →ₐ[A] D ⊗[A] D := Algebra.TensorProduct.includeLeft
  let r : D →ₐ[A] D ⊗[A] D := Algebra.TensorProduct.includeRight
  let θ : D ⊗[A] D →ₐ[A] B := q.comp (Algebra.TensorProduct.lmul' A)
  have hl (p) : θ ((l.comp m) p) = g p := by
    change q (m p * (1 : D)) = g p
    rw [mul_one, hq]
  have hr (p) : θ ((r.comp m) p) = g p := by
    change q ((1 : D) * m p) = g p
    rw [one_mul, hq]
  have hz (i) : l.comp m (F i) = r.comp m (F i) := by
    have he : m (F i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self i))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, he, map_zero, map_zero]
  obtain ⟨e, he, he'⟩ := annihilator (A := A) (T := D ⊗[A] D) (ι := Fin n) (l.comp m)
    (r.comp m) θ g hl hr F hz hF'
  refine ⟨e, fun x ↦ ?_, he'⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact he p

end ScottishTwenty.Ordinary
end
