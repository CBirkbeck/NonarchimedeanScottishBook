module

public import LocalPerfectoid.Questions.Q39.FiniteTest
public import LocalPerfectoid.Questions.Q39.AdicCriterion
public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # Finite arrays for integral cohomology of sheafy Tate rings

The exponent is preserved on a fixed plus ring. Allowing any scalar
invertible in the ambient ring makes the test independent of the open
subring of power-bounded elements used to write the equations.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

open TauCeti TauCeti.Huber
open scoped Integral

namespace Change

variable {B : Type} [CommRing B] {R : Subring B}

/-- A criterion using only the abstract inclusion of rings. The scalar
is common to all lists and cycles. The list h can depend on the finite
family of cycles. -/
def UnitFiniteEquations (R : Subring B) (j : ℕ) : Prop :=
  ∃ w : R, IsUnit (w : B) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), ideal (R.subtype ∘ g) = ⊤ →
      ∀ {T : Type} [Finite T] (i : T → Fin j) (x : ∀ a, Cochains R ι ((i a).val + 2)),
        (∀ a, Entries g (x a)) → (∀ a, differential g _ (x a) = 0) →
        ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (h : κ → R), ideal (R.subtype ∘ h) = ⊤ ∧
          ∀ a, ∃ y : Cochains R (ι × κ) ((i a).val + 1), Entries (combine g h) y ∧
            ∀ t, differential (combine g h) _ y t =
              w * ((∏ b, h (t b).2) * x a (Prod.fst ∘ t))

theorem unitFiniteEquations_iff [TopologicalSpace B] [IsTopologicalRing B] {π : R}
    (ho : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B)) (j : ℕ) :
    UnitFiniteEquations R j ↔ UnitTest R j := by
  unfold UnitFiniteEquations UnitTest
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [test_iff ho hπ, point_iff_finite_equations]
  constructor
  · intro ht ι _ _ g hg T _ i x hx hd
    obtain ⟨κ, hκ, hn, h, hh, he⟩ := ht g ((adm_iff ho hπ g).mp hg) i x hx hd
    exact ⟨κ, hκ, hn, h, (adm_iff ho hπ h).mpr hh, he⟩
  intro ht ι _ _ g hg T _ i x hx hd
  obtain ⟨κ, hκ, hn, h, hh, he⟩ := ht g ((adm_iff ho hπ g).mpr hg) i x hx hd
  exact ⟨κ, hκ, hn, h, (adm_iff ho hπ h).mp hh, he⟩

end Change

variable {B : Type} [CommRing B] {R : Subring B} {π : R}
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B]

section Adic

variable {P : PairOfDefinition B} (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ R) (hs : (Integral.sections P R).IsSheaf)
  (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))

include hπ ho in
/-- An exact test for a prescribed power, including the empty degree range. -/
theorem power_iff_finite_equations (N j : ℕ) :
    (∀ k : Fin j, ∀ z : Integral.H hR hP hs (k.val + 1), π ^ N • z = 0) ↔
      FiniteEquations π (π ^ N) j := by
  rw [← point_iff_finite_equations]
  cases j with
  | zero => exact ⟨fun _ _ _ _ _ _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ j => exact Thick.range_iff_point hR hP hs hπ ho N j

include hπ ho in
/-- Denominator one without a coherent model or a presentation. -/
theorem adic_iff_finite_equations (j : ℕ) :
    (∀ k : Fin j, ∃ u : R, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H hR hP hs (k.val + 1), u • z = 0) ↔
        ∃ N : ℕ, FiniteEquations π (π ^ N) j :=
  (adic_iff_point hR hP hs hπ ho j).trans
    (exists_congr fun _ ↦ point_iff_finite_equations ..)

include ho in
/-- Write the equations in any open subring of power-bounded elements. -/
theorem adic_iff_unitFiniteEquations {S : Subring B}
    (hS : ∀ ⦃x⦄, x ∈ S → IsPowerBounded x) (hopen : IsOpen (S : Set B)) (j : ℕ) :
    (∀ k : Fin j, ∃ u : R, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H hR hP hs (k.val + 1), u • z = 0) ↔
        Change.UnitFiniteEquations S j := by
  obtain ⟨a, ha⟩ := Change.exists_pseudo ho
  obtain ⟨b, hb⟩ := Change.exists_pseudo hopen
  rw [adic_iff_point hR hP hs ha ho, Change.unitFiniteEquations_iff hopen hb,
    Change.unitTest_iff hopen hb]
  exact Change.exists_power_iff ho hopen ha hb hR hS j

end Adic

/-- For every complete Hausdorff sheafy Tate pair we can use the plus
ring itself, or any other open subring of power-bounded elements. -/
theorem pair_iff_unitFiniteEquations (S : Pair B) (P : PairOfDefinition B)
    (hP : P.ringOfDefinition ≤ S.plus) (hs : (Integral.sections P S.plus).IsSheaf)
    (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (ho : IsOpen (R : Set B)) (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : Integral.H S.isRingOfIntegralElements.isPowerBounded_of_mem hP hs (k.val + 1),
        u • z = 0) ↔ Change.UnitFiniteEquations R j :=
  adic_iff_unitFiniteEquations _ hP hs S.isRingOfIntegralElements.isOpen hR ho j

end ScottishThirtyNine.Charts
end
