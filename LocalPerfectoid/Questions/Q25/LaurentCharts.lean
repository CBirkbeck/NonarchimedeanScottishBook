module
public import LocalPerfectoid.Questions.Q25.BinaryCharts
import TauCeti.RingTheory.Huber.LocalizationTopology.StronglyNoetherian
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction

/-! # Realization of a Laurent cut by an effective square of affinoid opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq

namespace AffineOpen
variable {X : PreAdicSpace.{0}} (a : AffineOpen X)

variable (f : a.B)
local notation "L" => (insert f {1} : Finset a.B)
local notation "M" => ({1} : Finset a.B)
local notation "O" => ({f * f, f, 1} : Finset a.B)

theorem laurent_loci :
    (spaBasicOpen a.S.plus L 1 : Set (spa a.S.plus)) =
      {x : spa a.S.plus | x.val.valuation f ≤ 1} ∧
    (spaBasicOpen a.S.plus M f : Set (spa a.S.plus)) =
      {x : spa a.S.plus | 1 ≤ x.val.valuation f} ∧
    (spaBasicOpen a.S.plus O (1 * f) : Set (spa a.S.plus)) =
      {x : spa a.S.plus | x.val.valuation f = 1} := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_spaBasicOpen, mem_rationalSubset_iff,
      x.property, true_and, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      ← valuation_le_iff, map_zero, map_one, map_mul, one_mul, le_refl, and_true]
  · simp
  · exact ⟨And.left, fun h ↦ ⟨h, not_le_of_gt (zero_lt_one.trans_le h)⟩⟩
  · constructor
    · rintro ⟨⟨h, h'⟩, h₀⟩
      exact le_antisymm (le_of_mul_le_mul_right (by rw [one_mul]; exact h) (lt_of_not_ge h₀)) h'
    · intro h
      simp [h]

/-- Both halves and the overlap of the Laurent cut are realized by open
immersions, and the resulting ring maps form an effective square. -/
theorem laurent_charts [IsStronglyNoetherian a.B] :
    ∃ (b c d : AffineOpen X) (_ : IsStronglyNoetherian b.B)
      (_ : IsStronglyNoetherian c.B) (_ : IsStronglyNoetherian d.B)
      (l : b.A ⟶ a.A) (r : c.A ⟶ a.A) (p : d.A ⟶ b.A) (q : d.A ⟶ c.A),
      IsOpenImmersion l ∧ IsOpenImmersion r ∧ IsOpenImmersion p ∧ IsOpenImmersion q ∧
        l ≫ a.j = b.j ∧ r ≫ a.j = c.j ∧ p ≫ b.j = d.j ∧ q ≫ c.j = d.j ∧
          p ≫ l = q ≫ r ∧
          Set.range l.base = {x : spa a.S.plus | x.val.valuation f ≤ 1} ∧
          Set.range r.base = {x : spa a.S.plus | 1 ≤ x.val.valuation f} ∧
          Set.range (p ≫ l).base = {x : spa a.S.plus | x.val.valuation f = 1} ∧
          Effective (a.pull b l).toRingHom (a.pull c r).toRingHom
            (b.pull d p).toRingHom (c.pull d q).toRingHom := by
  let P := a.Q
  let S₁ := Localization.Away (1 : a.B)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  have h₁ : IsOpen (Ideal.span (L : Set a.B) : Set a.B) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one]
    exact isOpen_univ
  have h₂ : IsOpen (Ideal.span (M : Set a.B) : Set a.B) := by simp
  have h₁₂ : IsOpen (Ideal.span (O : Set a.B) : Set a.B) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one]
    exact isOpen_univ
  let d₁ := P.hasDenominatorPower_of_isOpen_span L 1 S₁ h₁
  let d₂ := P.hasDenominatorPower_of_isOpen_span M f S₂ h₂
  let d₁₂ := P.hasDenominatorPower_of_isOpen_span O (1 * f) S₁₂ h₁₂
  let := P.locUniformSpace L 1 S₁ d₁
  have := P.isUniformAddGroup_locUniformSpace L 1 S₁ d₁
  have := P.isTopologicalRing_locUniformSpace L 1 S₁ d₁
  have := P.isTateRing_completion_locTopology_of_isTateRing L 1 S₁ d₁
  let := P.locUniformSpace M f S₂ d₂
  have := P.isUniformAddGroup_locUniformSpace M f S₂ d₂
  have := P.isTopologicalRing_locUniformSpace M f S₂ d₂
  have := P.isTateRing_completion_locTopology_of_isTateRing M f S₂ d₂
  let := P.locUniformSpace O (1 * f) S₁₂ d₁₂
  have := P.isUniformAddGroup_locUniformSpace O (1 * f) S₁₂ d₁₂
  have := P.isTopologicalRing_locUniformSpace O (1 * f) S₁₂ d₁₂
  have := P.isTateRing_completion_locTopology_of_isTateRing O (1 * f) S₁₂ d₁₂
  have := P.isStronglyNoetherian_completion L 1 S₁ d₁
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one)
  have := P.isStronglyNoetherian_completion M f S₂ d₂
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one)
  have := P.isStronglyNoetherian_completion O (1 * f) S₁₂ d₁₂
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one)
  obtain ⟨hl, hr, ho⟩ := laurent_loci a f
  have cl := chart_on_loc a L 1 S₁ d₁ (by simp)
  have cr := chart_on_loc a M f S₂ d₂ (by simp)
  have co := chart_on_loc a O (1 * f) S₁₂ d₁₂ (by simp)
  rw [hl] at cl
  rw [hr] at cr
  rw [ho] at co
  exact binary_charts a f cl cr co
    (P.eq_restrictionRingHom L 1 S₁ d₁ O (1 * f) S₁₂ d₁₂ f rfl (by simp))
    (P.eq_restrictionRingHom M f S₂ d₂ O (1 * f) S₁₂ d₁₂ 1 (mul_comm 1 f) (by simp))
    (Descent.laurent P f S₁ S₂ S₁₂ d₁ d₂ d₁₂)

end AffineOpen
end ScottishTwentyFive.Eventual.Rigid
end
