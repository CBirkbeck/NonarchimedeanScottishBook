module
public import LocalPerfectoid.Questions.Q39.UnitBound
public import LocalPerfectoid.Questions.Q39.Supports
public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # The intrinsic ring ignores isolated zero-dimensional components -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber

/-- An abstract ring condition. Only the nonfield minimal prime
quotients are involved in recovering the model. -/
def Model {B : Type} [CommRing B] (R : Subring B) : Prop :=
  ∀ x : B, x ∈ R ↔ ∀ p ∈ minimalPrimes B, ¬p.IsMaximal →
    UnitBound (Ideal.Quotient.mk p x)

/-- A criterion involving only the abstract commutative ring and the
upper degree. The model, when it exists, is uniquely determined. -/
def Criterion (B : Type) [CommRing B] (j : ℕ) : Prop :=
  ∃ R : Subring B, Model R ∧ Change.UnitTest R j

theorem Model.unique {B : Type} [CommRing B] {R S : Subring B} (hr : Model R) (hs : Model S) :
    R = S := by
  ext x
  exact (hr x).trans (hs x).symm

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B)

local notation "O" => powerBoundedSubring B
variable (e : powerBoundedSubring B) (he : IsIdempotentElem e)
  (hp : ∀ p ∈ minimalPrimes B, (p.IsMaximal → 1 - (e : B) ∈ p) ∧
                             (¬p.IsMaximal → (e : B) ∈ p))

omit [NormedAlgebra K B] [CompleteSpace B] in
theorem proj_sq (he : IsIdempotentElem e) : (1 - (e : B)) * (1 - e.val) = 1 - e.val := by
  have h : e.val * e.val = e.val := congrArg Subtype.val he.eq
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]

def projected : Subring B where
  carrier := {x | (1 - e.val) * x ∈ O}
  zero_mem' := by simp
  one_mem' := by simpa using (O).sub_mem (O).one_mem e.property
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, mul_add]; exact (O).add_mem hx hy
  neg_mem' {x} hx := by rw [Set.mem_ofPred_eq, mul_neg]; exact (O).neg_mem hx
  mul_mem' {x y} hx hy := by
    change (1 - e.val) * (x * y) ∈ O
    rw [← proj_sq e he, mul_mul_mul_comm]
    exact (O).mul_mem hx hy

omit [NormedAlgebra K B] [CompleteSpace B] in
theorem le_projected : O ≤ projected e he :=
  fun _ hx ↦ (O).mul_mem ((O).sub_mem (O).one_mem e.property) hx

omit [CompleteSpace B] [NormedAlgebra K B] in
theorem open_projected [IsHuberRing B] : IsOpen (projected e he : Set B) :=
  (isOpen_powerBoundedSubring B).preimage
  (show Continuous (fun x : B ↦ (1 - e.val) * x) from continuous_const.mul continuous_id)

include hB hp in
theorem projected_model : Model (projected e he) := by
  intro x
  change (1 - e.val) * x ∈ O ↔ _
  rw [mem_powerBoundedSubring, hB.isPowerBounded_iff_supSeminorm_le_one,
    hB.supSeminorm_eq_iSup_minimalPrimes]
  have test (p : Ideal B) (h : p ∈ minimalPrimes B) (hn : ¬p.IsMaximal) :
      UnitBound (Ideal.Quotient.mk p x) ↔
        supSeminorm K (Ideal.Quotient.mk p ((1 - e.val) * x)) ≤ 1 := by
    have : p.IsPrime := h.1.1
    rw [map_mul, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr ((hp p h).2 hn),
      sub_zero, one_mul]
    exact unitBound_iff (hB.quotient p) (fun h ↦ hn (Ideal.Quotient.maximal_of_isField _ h))
  constructor
  · intro hx p h hn
    apply (test p h hn).mpr
    have := hB.isNoetherianRing
    have : Finite (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
    exact (le_ciSup (f := fun q : minimalPrimes B ↦ supSeminorm K
      (Ideal.Quotient.mk q.val ((1 - e.val) * x))) (Set.finite_range _).bddAbove ⟨p, h⟩).trans hx
  intro hx
  apply Real.iSup_le _ zero_le_one
  rintro ⟨p, h⟩
  by_cases hm : p.IsMaximal
  · change supSeminorm K (Ideal.Quotient.mk p ((1 - e.val) * x)) ≤ 1
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ((hp p h).1 hm), zero_mul,
      supSeminorm_zero]
    exact zero_le_one
  exact (test p h hm).mp (hx p h hm)

end ScottishThirtyNine.Charts.Intrinsic
end
