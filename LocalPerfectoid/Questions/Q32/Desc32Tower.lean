module
public import LocalPerfectoid.Questions.Q32.NilSheafyCoordinates
public import LocalPerfectoid.Shared.Translation

/-!
# Towers of completed rational charts
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open Topology TensorProduct

variable {T : Type} [CommRing T]

variable {C₀ : Type} [CommRing C₀] [UniformSpace C₀] [IsTopologicalRing C₀] [IsTateRing C₀]

/-- Maps obtained by any finite succession of completed rational localizations. -/
inductive Tower (t₀ : T →+* C₀) :
    ∀ {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C],
      (T →+* C) → Prop
  | base : Tower t₀ t₀
  | chart {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C]
      {t : T →+* C} (h : Tower t₀ t) (P : PairOfDefinition C) (c : RationalChart C) :
      Tower t₀ ((c.ι P).comp t)

/-- Closedness and flatness on all iterated charts over the coefficient ring. -/
def Good (J : Ideal T) (t₀ : T →+* C₀) : Prop :=
  ∀ {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C]
    {t : T →+* C}, Tower t₀ t →
      IsClosed (J.map t : Set C) ∧ (letI := t.toAlgebra; Module.Flat T C)

variable {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C]
    {t₀ : T →+* C₀} {t : T →+* C}

theorem Tower.stable [IsStablyUniform C₀] (h : Tower t₀ t) : IsStablyUniform C := by
  induction h with
  | base => infer_instance
  | chart _ P c ih =>
    exact P.isStablyUniform_completion_locTopology c.nums c.den (Localization.Away c.den)
      (c.hden P) (by rw [c.span]; exact isOpen_univ)

theorem Tower.addGroup [IsUniformAddGroup C₀] (h : Tower t₀ t) : IsUniformAddGroup C := by
  cases h <;> infer_instance

theorem Tower.complete [CompleteSpace C₀] (h : Tower t₀ t) : CompleteSpace C := by
  cases h <;> infer_instance

theorem Tower.hausdorff [T2Space C₀] (h : Tower t₀ t) : T2Space C := by
  cases h <;> infer_instance

end LocalPerfectoid.ScottishBook.Desc32
