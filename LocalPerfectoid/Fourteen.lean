module

public import LocalPerfectoid.FourteenCompletion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField

/-!
# Problem 14 — perfectoid completion does not imply APF

We use the absolute upper ramification filtration over the base local field.
The openness at depth zero already forces the unramified part of an APF
extension to be finite. The algebraic closure has infinite unramified part.
-/

@[expose] public section
noncomputable section

namespace ScottishFourteen
open TauCeti TauCeti.LocalFieldsRamification TauCeti.Perfectoid Valued
open scoped Pointwise

section LocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

/-- The absolute subgroup fixing the chosen extension pointwise. -/
abbrev fixingGroup (E : IntermediateField K (AlgebraicClosure K)) :
    Subgroup (Field.absoluteGaloisGroup K) := E.fixingSubgroup

/-- The standard APF condition for an extension inside a fixed algebraic
closure. For each real upper index at least -1, the product of the
ramification group and the subgroup fixing the extension must be open. -/
def IsArithmeticallyProfinite (E : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ u : RamificationIndexDomain,
    IsOpen ((localAbsoluteUpperRamificationGroup K u : Set (Field.absoluteGaloisGroup K)) *
      (fixingGroup K E : Set (Field.absoluteGaloisGroup K)))

/-- At depth zero, APF implies that the unramified part of the extension
is finite. The Galois hypothesis on the algebraic closure holds in
characteristic zero. No normality of the intermediate field is needed. -/
theorem finite_unramified_part [IsGalois K (AlgebraicClosure K)]
    (E : IntermediateField K (AlgebraicClosure K))
    (h : IsArithmeticallyProfinite K E) :
    FiniteDimensional K ↥(E ⊓ maximalUnramifiedExtension K (AlgebraicClosure K)) := by
  let L := E ⊓ maximalUnramifiedExtension K (AlgebraicClosure K)
  have h₀ := h ⟨0, by norm_num⟩
  rw [localAbsoluteUpperRamificationGroup_zero] at h₀
  have h₁ : (1 : Field.absoluteGaloisGroup K) ∈
      (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K)) *
      (fixingGroup K E : Set (Field.absoluteGaloisGroup K)) :=
    ⟨1, (inertiaSubgroup K).one_mem, 1, (fixingGroup K E).one_mem, one_mul _⟩
  apply (InfiniteGalois.isOpen_iff_finite L).mp
  apply L.fixingSubgroup.isOpen_of_mem_nhds (g := 1)
  apply Filter.mem_of_superset (h₀.mem_nhds h₁)
  rintro _ ⟨σ, hσ, τ, hτ, rfl⟩
  rw [inertiaSubgroup_def] at hσ
  exact L.fixingSubgroup.mul_mem
    (IntermediateField.fixingSubgroup_le (show L ≤ _ from inf_le_right) hσ)
    (IntermediateField.fixingSubgroup_le (show L ≤ E from inf_le_left) hτ)

/-- The full algebraic closure fails APF already at depth zero. -/
theorem not_apf_top : ¬ IsArithmeticallyProfinite K ⊤ := by
  intro h
  have h₀ := h ⟨0, by norm_num⟩
  have hfix : fixingGroup K ⊤ = ⊥ := IntermediateField.fixingSubgroup_top
  rw [localAbsoluteUpperRamificationGroup_zero, hfix, Subgroup.coe_bot] at h₀
  exact not_isOpen_inertiaSubgroup K (by simpa using h₀)

/-- Infinite degree, witnessed by unramified extensions of every degree. -/
theorem infinite_degree : ¬ Module.Finite K (AlgebraicClosure K) := by
  intro h
  exact not_finiteDimensional_maximalUnramifiedExtension
    (K := K) (Ω := AlgebraicClosure K) inferInstance

end LocalField

/-- A counterexample for every prime. The top intermediate field is the
whole algebraic closure, definitionally `PadicAlgCl p`. The completion
uses the spectral norm extending the p-adic norm. -/
theorem problem14 (p : ℕ) [Fact p.Prime] :
    Algebra.IsAlgebraic ℚ_[p] (PadicAlgCl p) ∧
    ¬ Module.Finite ℚ_[p] (PadicAlgCl p) ∧
    IsAlgClosure (ZMod p) 𝓀[PadicAlgCl p] ∧
    Infinite 𝓀[PadicAlgCl p] ∧
    IsPerfectoidField p (UniformSpace.Completion (PadicAlgCl p)) ∧
    ¬ IsArithmeticallyProfinite ℚ_[p] ⊤ :=
  ⟨inferInstance, infinite_degree ℚ_[p], inferInstance, inferInstance,
    completion_perfectoid p, not_apf_top ℚ_[p]⟩

/-- The converse as a universally quantified implication is false,
even with an isometric embedding into the fixed algebraic closure. -/
theorem converse_false (p : ℕ) [Fact p.Prime] :
    ¬ ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
      [NormedAlgebra ℚ_[p] L] (ι : L →ₐ[ℚ_[p]] PadicAlgCl p),
      letI : IsUltrametricDist (UniformSpace.Completion L) := IsUltrametricDist.of_normedAlgebra L
      Isometry ι → Algebra.IsAlgebraic ℚ_[p] L → ¬ Module.Finite ℚ_[p] L →
      IsPerfectoidField p (UniformSpace.Completion L) →
      IsArithmeticallyProfinite ℚ_[p] ι.fieldRange := by
  intro h
  obtain ⟨ha, hi, -, -, hc, hn⟩ := problem14 p
  let ι := AlgHom.id ℚ_[p] (PadicAlgCl p)
  have htop : ι.fieldRange = ⊤ := AlgHom.fieldRange_eq_top.mpr Function.surjective_id
  have he := h (PadicAlgCl p) ι isometry_id ha hi hc
  exact hn (htop ▸ he)

end ScottishFourteen
