module

public import LocalPerfectoid.Questions.Q27.Geometry

/-! # A rational cover adapted to two marked points -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Geometry
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory TopologicalSpace UniformSpace Opposite ScottishThirtyNine.Charts
open scoped Classical

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [T0Space A] [CompleteSpace A] [IsTateRing A]
    (P : PairOfDefinition A)

local notation "O" => powerBoundedSubring A

def outer (y d : A) := spaBasicOpen O {d} y
def inner (y d : A) := spaBasicOpen O {y, d} d

omit [IsUniformAddGroup A] [T0Space A] [CompleteSpace A] in
theorem cover (y : A) (d : Aˣ) : outer y d ⊔ inner y d = ⊤ := by
  apply top_unique
  intro v _
  have hd : 0 < v.val.valuation (d : A) := pos_of_ne_zero (d.isUnit.map v.val.valuation).ne_zero
  rcases le_total (v.val.valuation (d : A)) (v.val.valuation y) with h | h
  · left
    change v ∈ outer y d
    rw [outer, mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨v.property, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst a
      exact (valuation_le_iff v.val _ _).mp h
    · rw [← valuation_le_iff, map_zero]
      exact (hd.trans_le h).not_ge
  · right
    change v ∈ inner y d
    rw [inner, mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨v.property, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl) <;> rw [← valuation_le_iff]
      · exact h
    · rw [← valuation_le_iff, map_zero]
      exact hd.not_ge

theorem outer_unit (y : A) (d : Aˣ) : IsUnit (g P (outer y d) y) := by
  apply denominator P
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span
    (show (d : A) ∈ (↑({(d : A)} : Finset A) : Set A) from Finset.mem_singleton_self _)) d.isUnit]
  exact isOpen_univ

theorem inner_ratio (y : A) (d : Aˣ) :
    g P (inner y d) ((↑d⁻¹ : A) * y) ∈ Plus P (inner y d) := by
  apply g_of_le
  intro v hv
  rw [inner, mem_spaBasicOpen, mem_rationalSubset_iff] at hv
  have h := (valuation_le_iff v.val y d).mpr (hv.2.1 y (Finset.mem_insert_self _ _))
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left h zero_le).trans_eq
    (by rw [← map_mul, Units.inv_mul, map_one])

end ScottishTwentySeven.Geometry
end
