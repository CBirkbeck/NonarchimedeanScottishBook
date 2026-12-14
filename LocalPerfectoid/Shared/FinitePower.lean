module
public import LocalPerfectoid.Shared.Finiteness

/-! # Bounded coefficient families under powers
For the uniform approximation argument one must take powers of sums
without losing a common finite set of generators or a common bound.
-/
public section
open TauCeti.Huber
open scoped Pointwise
namespace LocalPerfectoid.ScottishBook

theorem finitePower {A B I : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (g : Fin n → B) (a : I → Fin n → A)
    (ha : ∀ j, IsBounded (Set.range (fun i ↦ a i j))) (m : ℕ) (d : A) :
    ∃ (N : ℕ) (G : Fin N → B) (c : I → Fin N → A),
      (∀ j, IsBounded (Set.range (fun i ↦ c i j))) ∧
      ∀ i, Fintype.linearCombination A G (c i) = d • (Fintype.linearCombination A g (a i)) ^ m := by
  classical
  let e := (Fintype.equivFin (Fin m → Fin n)).symm
  refine ⟨_, (fun j ↦ ∏ k, g (e j k)), (fun i j ↦ d * ∏ k, a i (e j k)), ?_, ?_⟩
  · intro j
    have hb (s : Finset (Fin m)) : IsBounded (Set.range (fun i ↦ ∏ k ∈ s, a i (e j k))) := by
      induction s using Finset.induction_on with
      | empty =>
        apply (isBounded_singleton (1 : A)).subset
        rintro _ ⟨i, rfl⟩
        simp
      | @insert k s hk ih =>
        apply ((ha (e j k)).mul ih).subset
        rintro _ ⟨i, rfl⟩
        simp only [Finset.prod_insert hk]
        exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self i)
    apply ((isBounded_singleton d).mul (hb Finset.univ)).subset
    rintro _ ⟨i, rfl⟩
    exact Set.mul_mem_mul rfl (Set.mem_range_self i)
  · intro i
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
      Fintype.sum_pow, Finset.smul_sum]
    apply Fintype.sum_equiv e
    intro j
    simp only [Algebra.smul_def, map_mul, map_prod, Finset.prod_mul_distrib, mul_assoc]

end LocalPerfectoid.ScottishBook
