module

public import LocalPerfectoid.Questions.Q25.ApproxStrict

/-! # Contraction of nonconstant Frobenius coordinates -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A]
    (hA : IsAffinoidAlgebra K A) [Fintype I]

local notation "s" => supSeminorm K

include hA in
theorem sum_le (a : I → A) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ i, s (a i) ≤ δ) :
    s (∑ i, a i) ≤ δ := by
  classical
  have aux (v : Finset I) : s (∑ i ∈ v, a i) ≤ δ := by
    induction v using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, supSeminorm_zero] using hδ
    | insert i v hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA.supSeminorm_add_le _ _).trans (max_le (h i) ih)
  exact aux _

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p] (e : ℕ)
    (t : I → A) (h : A) (ψ : A →ₐ[K] A)
local notation "G" => iterateFrobenius A p e

include hA in
/-- If the basis elements become powers up to η, applying ψ to a
representation with exceptional coefficients of size at most δ gives
a power approximation up to δη, after clearing the transformed denominator. -/
theorem improve (x a : A) (y : I → A)
    (he : G h * x = G a + ∑ i, G (y i) * t i)
    (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hy : ∀ i, s (G (y i)) ≤ δ)
    (ht : ∀ i, ∃ w, s (ψ (t i) - G w) ≤ η) :
    ∃ b, s (G (ψ h) * ψ x - G b) ≤ δ * η := by
  choose w hw using ht
  have comm (v : A) : ψ (G v) = G (ψ v) := map_pow ψ v _
  have hh := congrArg ψ he
  simp only [map_mul, map_add, map_sum, comm] at hh
  refine ⟨ψ a + ∑ i, ψ (y i) * w i, ?_⟩
  rw [hh, map_add, map_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply sum_le hA _ _ (mul_nonneg hδ hη)
  intro i
  rw [map_mul, ← mul_sub, ← comm]
  exact (hA.supSeminorm_mul_le _ _).trans (mul_le_mul
    ((hA.supSeminorm_map_le hA ψ _).trans (hy i)) (hw i)
    (supSeminorm_nonneg _) hδ)

variable (hh : supSeminorm K (iterateFrobenius A p e h) ≤ 1)
    (hi : ∀ z, supSeminorm K (iterateFrobenius A p e (ψ h) * z) = supSeminorm K z)
    (hort : ∀ (a : A) (y : I → A) (i : I),
      supSeminorm K (iterateFrobenius A p e (y i)) ≤ supSeminorm K (iterateFrobenius A p e a + ∑ j,
      iterateFrobenius A p e (y j) * t j))

include hA hi hh hort in
/-- Remove the transformed denominator in the estimate. Orthogonality
only needs to hold on the original ring. -/
theorem detect (x b : A) (z : I → A)
    (hx : G h * x = G b + ∑ i, G (z i) * t i)
    (δ : ℝ) (hx' : ∃ u, s (G (ψ h) * x - G u) ≤ δ) (i : I) :
    s (G (z i)) ≤ δ := by
  obtain ⟨u, hu⟩ := hx'
  have hle := hort (ψ h * b - h * u) (fun j ↦ ψ h * z j) i
  rw [map_mul, hi] at hle
  apply hle.trans
  have he : G (ψ h * b - h * u) + ∑ j, G (ψ h * z j) * t j =
      G h * (G (ψ h) * x - G u) := by
    rw [map_sub, map_mul, map_mul, mul_sub, mul_left_comm, hx, mul_add]
    simp only [map_mul, mul_assoc, Finset.mul_sum]
    abel
  rw [he]
  exact (hA.supSeminorm_mul_le _ _).trans
    ((mul_le_of_le_one_left (supSeminorm_nonneg _) hh).trans hu)

include hA hi hh hort in
theorem contract (hspan : ∀ x, ∃ a, ∃ y : I → A, G h * x = G a + ∑ i, G (y i) * t i)
    (η : ℝ) (hη : 0 ≤ η) (ht : ∀ i, ∃ w, s (ψ (t i) - G w) ≤ η)
    (x : A) (hx : s x ≤ 1) (m : ℕ) :
    ∃ a, ∃ y : I → A, G h * ((ψ ^ m) x) = G a + ∑ i, G (y i) * t i ∧
      ∀ i, s (G (y i)) ≤ η ^ m := by
  induction m with
  | zero =>
    obtain ⟨a, y, hy⟩ := hspan x
    refine ⟨a, y, hy, fun i ↦ ?_⟩
    have hle := hort a y i
    rw [← hy] at hle
    rw [pow_zero]
    exact hle.trans ((hA.supSeminorm_mul_le _ _).trans
      ((mul_le_of_le_one_left (supSeminorm_nonneg _) hh).trans hx))
  | succ m ih =>
    obtain ⟨a, y, he, hy⟩ := ih
    have h' := improve hA p e t h ψ _ a y he _ η (pow_nonneg hη _) hη hy ht
    obtain ⟨b, z, hz⟩ := hspan (ψ ((ψ ^ m) x))
    rw [pow_succ', pow_succ η]
    exact ⟨b, z, hz, detect hA p e t h ψ hh hi hort _ b z hz _ h'⟩

end ScottishTwentyFive.Eventual.EqualChar
end
