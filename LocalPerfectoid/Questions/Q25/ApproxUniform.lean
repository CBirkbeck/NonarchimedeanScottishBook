module

public import LocalPerfectoid.Questions.Q25.ApproxContract

/-! # A bounded test using orthogonal Frobenius coordinates -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) [Fintype I] (f : A →ₐ[K] A)
    (p : ℕ) [hp : Fact p.Prime] [CharP A p] [IsPerfectoidField p K] (e : ℕ)

local notation "s" => supSeminorm K
local notation "G" => iterateFrobenius A p e
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

/-- At a common iterate the finitely many elements acquire approximate
roots of any prescribed depth. -/
theorem powers (H : Condition hA f p) (t : I → A) (ht : ∀ i, s (t i) ≤ 1) :
    ∃ (m : ℕ) (η : ℝ), 0 ≤ η ∧ η < 1 ∧ ∀ i, ∃ w, s ((f ^ m) (t i) - G w) ≤ η := by
  let a (i : I) : powerBoundedSubring A := ⟨t i, mem_powerBoundedSubring.mpr
    (hA.isPowerBounded_iff_supSeminorm_le_one.mpr (ht i))⟩
  choose l y hy using fun i ↦ deep_iterate p τ ((condition_iff hA f p).mp H) (r (a i)) e
  let m := Finset.univ.sup l
  have hm (i : I) : l i ≤ m := Finset.le_sup (f := l) (Finset.mem_univ i)
  choose b hb using fun i ↦ Ideal.Quotient.mk_surjective ((τ ^ (m - l i)) (y i))
  have herr (i : I) : s ((f ^ m) (t i) - G (b i : A)) < 1 := by
    have hzero : r (((f.powerBoundedMap hA hA) ^ m) (a i) - (b i) ^ (p ^ e)) = 0 := by
      rw [map_sub, reduction_pow, map_pow, hb, ← map_pow, ← hy, sub_eq_zero]
      change (τ ^ m) (r (a i)) = ((τ ^ (m - l i)) * (τ ^ l i)) (r (a i))
      rw [← pow_add, Nat.sub_add_cancel (hm i)]
    have h := hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    change s ((((f.powerBoundedMap hA hA) ^ m) (a i) : A) - (↑((b i) ^ (p ^ e)) : A)) < 1 at h
    rw [Subring.coe_pow, pb_pow, pow_apply] at h
    exact h
  let g : Option I → ℝ := fun o ↦ o.elim 0 fun i ↦ s ((f ^ m) (t i) - G (b i : A))
  refine ⟨m, Finset.univ.sup' Finset.univ_nonempty g, Finset.le_sup' g (Finset.mem_univ none), ?_,
    fun i ↦ ⟨b i, Finset.le_sup' g (Finset.mem_univ (some i))⟩⟩
  refine (Finset.sup'_lt_iff _).mpr ?_
  rintro (_ | i) _
  · exact zero_lt_one
  · exact herr i

variable [IsReduced A]

/-- Uniform approximation at every positive precision. The denominator
is fixed once and for all, independently of the precision and the element. -/
theorem uniform (H : Condition hA f p)
    (hfin : (iterateFrobenius A p e).Finite)
    (h : A) (hh : s (G h) ≤ 1) (hi : ∀ m : ℕ, ∀ x, s (G ((f ^ m) h) * x) = s x)
    (hr : ∀ x y, G h * x = G y → ∃ z, x = z ^ p)
    (t : I → A) (ht : ∀ i, s (t i) ≤ 1)
    (hort : ∀ (a : A) (y : I → A) (i : I),
      s (G (y i)) ≤ s (G a + ∑ j, G (y j) * t j))
    (hspan : ∀ x, ∃ a, ∃ y : I → A, G h * x = G a + ∑ i, G (y i) * t i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ x, s x ≤ 1 → ∃ z, s ((f ^ m) x - z ^ p) ≤ δ := by
  obtain ⟨n, η, hη, hη', ht'⟩ := powers hA f p e H t ht
  obtain ⟨ε, hε, hc⟩ := cancel hA p e hfin (G h) hr hδ
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε hη'
  refine ⟨n * l, fun x hx ↦ ?_⟩
  obtain ⟨a, y, he, hy⟩ := contract hA p e t h (f ^ n) hh (hi n) hort hspan η hη ht' x hx l
  rw [pow_mul]
  apply hc _ a
  change s (G h * ((f ^ n) ^ l) x - G a) < ε
  rw [he, add_sub_cancel_left]
  apply lt_of_le_of_lt _ hl
  apply sum_le hA _ _ (pow_nonneg hη _)
  intro i
  exact (hA.supSeminorm_mul_le _ _).trans
    ((mul_le_of_le_one_right (supSeminorm_nonneg _) (ht i)).trans (hy i))

end ScottishTwentyFive.Eventual.EqualChar
end
