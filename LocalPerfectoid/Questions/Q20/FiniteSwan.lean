module

public import LocalPerfectoid.Questions.Q20.FiniteUnramified
public import LocalPerfectoid.Questions.Q20.PresentedReduced
public import LocalPerfectoid.Questions.Q20.SwanCriterion
public import LocalPerfectoid.Questions.Q20.BoundedFields
public import LocalPerfectoid.Questions.Q20.ArcDVR
public import LocalPerfectoid.Questions.Q20.RadicalPower

/-! # Finite presentation, Swan seminormality and étaleness -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace

variable (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]

include p in
/-- A finitely generated radical ideal in a perfectoid Tate ring is idempotent. -/
theorem fg_idempotent (I : Ideal A) (hf : I.FG) (hr : I.IsRadical) : I ^ 2 = I :=
  idempotent_of_dense_square I hf hr (Double.dense_square p I (closed_of_fg_radical I hf hr) hr)

include p in
/-- In the finitely presented case Swan seminormality forces projectivity.
No topology on the target is part of the assumptions. -/
theorem fp_etale_iff_swan [Module.FinitePresentation A B] :
    Algebra.Etale A B ↔ SwanSeminormal B := by
  constructor
  · exact fun h ↦ ((Content.etale_iff_projective_swan (A := A) (B := B) p).mp h).2
  intro hs
  have := reduced_of_swan hs
  have := fp_unramified A B p hs
  exact fp_etale_of_unramified p A B

include p in
/-- The algebra-presentation version for a finite morphism. -/
theorem finite_etale_iff_swan [Module.Finite A B] [Algebra.FinitePresentation A B] :
    Algebra.Etale A B ↔ SwanSeminormal B := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation A B
  exact fp_etale_iff_swan p A B

/-- Bounded products of fields admit the ordinary completion result with no
assumption of finite presentation or separatedness of the module topology. -/
theorem bounded_product_completion [Module.Finite A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [IsModuleTopology A B] {ι : Type} {E : ι → Type} [∀ i, NormedField (E i)]
    (ρ : ∀ i, A →+* E i) (sep : ∀ x y, (∀ i, ρ i x = ρ i y) → x = y)
    (bdd : ∀ x, ∃ C : ℝ, ∀ i, ‖ρ i x‖ ≤ C)
    (full : ∀ y : (∀ i, E i), ∀ C : ℝ, (∀ i, ‖y i‖ ≤ C) → ∃ x, ∀ i, ρ i x = y i)
    (hs : SwanSeminormal B) {C : ℝ} (u : ∀ i, E i) (hu : ∀ i, 1 < ‖u i‖)
    (hC : ∀ i, ‖u i‖ ≤ C) : IsPerfectoidTateRing p (Completion B) := by
  have := reduced_of_swan hs
  exact (fibers_iff p A B).mpr fun q _ ↦ FieldProduct.reduced_fiber ρ sep bdd full hs u hu hC q

end ScottishTwenty.Ordinary
end
