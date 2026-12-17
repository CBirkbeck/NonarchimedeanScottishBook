module

public import LocalPerfectoid.Questions.Q39.Projected
public import LocalPerfectoid.Questions.Q39.Isolated

/-! # An intrinsic criterion for bounded integral adic cohomology

The defining predicate uses only the abstract ring and a natural number.
On isolated zero-dimensional components it allows all scalars. They
annihilate the corresponding positive chart cohomology on both models.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber
open scoped Integral

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [IsHuberRing B] (hB : IsAffinoidAlgebra K B)

local notation "O" => powerBoundedSubring B
variable (e : powerBoundedSubring B) (he : IsIdempotentElem e)
  (hp : ∀ p ∈ minimalPrimes B, (p.IsMaximal → 1 - (e : B) ∈ p) ∧
                             (¬p.IsMaximal → (e : B) ∈ p))

omit [NormedAlgebra K B] [CompleteSpace B] [IsHuberRing B] in
theorem ignored {π : projected e he} (hπ : IsUnit (π : B))
    {α : Type} [Fintype α] (f : α → projected e he) (hf : Admissible f π)
    {k : ℕ} (x : H f k) :
    (⟨e.val, le_projected e he e.property⟩ : projected e he) • x = 0 := by
  obtain ⟨n, hn⟩ := chart_torsion f hf x
  let t := (hπ.pow n).unit
  have hm : e.val * (↑t⁻¹ : B) ∈ projected e he := by
    change (1 - e.val) * (e.val * (↑t⁻¹ : B)) ∈ O
    have h : e.val * e.val = e.val := congrArg Subtype.val he.eq
    rw [← mul_assoc, sub_mul, one_mul, h, sub_self, zero_mul]
    exact (O).zero_mem
  let r : projected e he := ⟨_, hm⟩
  have hr : (⟨e.val, le_projected e he e.property⟩ : projected e he) = r * π ^ n := by
    apply Subtype.ext
    change e.val = (e.val * (↑t⁻¹ : B)) * (↑(π ^ n) : B)
    rw [Subring.coe_pow, mul_assoc, (hπ.pow n).val_inv_mul, mul_one]
  rw [hr, mul_smul, hn, smul_zero]

omit [CompleteSpace B] [NormedAlgebra K B] [IsHuberRing B] in
theorem model_test_of_vanishing [IsTateRing B]
    (hvans : ∀ {π : O}, IsUnit (π : B) → ∀ {α : Type} [Fintype α] [Nonempty α]
      {f : α → O}, Admissible f π → ∀ {k : ℕ} (z : H f k), e • z = 0)
    (j : ℕ) : Change.UnitTest O j ↔ Change.UnitTest (projected e he) j := by
  let R := projected e he
  let E : R := ⟨e.val, le_projected e he e.property⟩
  have ho := isOpen_powerBoundedSubring B
  have hr := open_projected e he
  obtain ⟨π, hπ⟩ := Change.exists_pseudo ho
  let a : R := ⟨π.val, le_projected e he π.property⟩
  have ha : IsPseudoUniformizer (a : B) := hπ
  have hu (s : R) : IsIntegral O ((1 - e.val) * s.val) :=
    isIntegral_algebraMap (R := O) (A := B) (x := ⟨_, s.property⟩)
  have hv (s : O) : IsIntegral R (1 * s.val) := by
    rw [one_mul]
    exact isIntegral_algebraMap (R := R) (A := B) (x := ⟨_, le_projected e he s.property⟩)
  rw [Change.unitTest_iff ho hπ, Change.unitTest_iff hr ha]
  constructor
  · rintro ⟨n, ht⟩
    have hh : PointTest a ((1 - E) * a ^ n) j := Change.point_transfer
      (x := π ^ n) ho hr hπ ha hu hv (y := (1 - E) * a ^ n) (by
      rw [one_mul, mul_comm (↑(π ^ n) : B), Subring.coe_pow, Subring.coe_mul, Subring.coe_pow]
      rfl) ht
    refine ⟨n, ?_⟩
    intro α _ _ f hf k x
    obtain ⟨β, hβ, hne, h, hd, hz⟩ := hh f hf k x
    rw [mul_smul, sub_smul, one_smul, ignored e he ha.isUnit f hf, sub_zero] at hz
    exact ⟨β, hβ, hne, h, hd, hz⟩
  rintro ⟨n, ht⟩
  have hh : PointTest π ((1 - e) * π ^ n) j := Change.point_transfer (x := a ^ n) hr ho ha hπ hv hu
    (y := (1 - e) * π ^ n) (by
    rw [mul_one, Subring.coe_mul, Subring.coe_pow, Subring.coe_pow]
    rfl) ht
  refine ⟨n, ?_⟩
  intro α _ _ f hf k x
  obtain ⟨β, hβ, hne, h, hd, hz⟩ := hh f hf k x
  rw [mul_smul, sub_smul, one_smul, hvans hπ.isUnit hf, sub_zero] at hz
  exact ⟨β, hβ, hne, h, hd, hz⟩

omit [IsHuberRing B] in
include hp hB in
theorem model_test (j : ℕ) : Change.UnitTest O j ↔ Change.UnitTest (projected e he) j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  exact model_test_of_vanishing e he (fun {π} hπ {α} _ _ {f} hf {k} z ↦
    Isolated.annihilates hB hπ hf e (fun p h ↦ (hp p h).2) z) j

omit [IsHuberRing B] in
omit [IsHuberRing B] in
include hB in
/-- The unit test can be recovered from the abstract ring even if the
supremum seminorm vanishes on a nonzero ideal. -/
theorem unitTest_iff (j : ℕ) : Change.UnitTest O j ↔ Criterion B j := by
  have := hB.isNoetherianRing
  obtain ⟨d, hd, h⟩ := Affinoid.exists_isolated_powerBounded B
  have hm := projected_model hB d hd h
  rw [model_test hB d hd h]
  exact ⟨fun ht ↦ ⟨_, hm, ht⟩, by rintro ⟨R, hR, ht⟩; rwa [hm.unique hR]⟩

variable (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus)

include hB hP in
theorem sheafy : (Integral.sections P S.plus).IsSheaf := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := hB.isStronglyNoetherian
  exact Integral.sheaf P hP S.isRingOfIntegralElements.isPowerBounded_of_mem

abbrev group (q : ℕ) :=
  Integral.H S.isRingOfIntegralElements.isPowerBounded_of_mem hP (sheafy hB S P hP) q

/-- A ring-theoretic criterion on B alone, valid for all Tate affinoids
over complete nontrivially valued nonarchimedean fields. -/
theorem bounded_iff (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : group hB S P hP (k.val + 1), u • z = 0) ↔ Criterion B j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := hB.isStronglyNoetherian
  have h := isRingOfIntegralElements_powerBoundedSubring B
  exact (pair_iff_unitTest S P hP h.isPowerBounded_of_mem h.isOpen j).trans (unitTest_iff hB j)

end ScottishThirtyNine.Charts.Intrinsic
end
