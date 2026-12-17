module
public import LocalPerfectoid.Questions.Q18.Successive
public import LocalPerfectoid.Questions.Q18.TowerModulus
public import LocalPerfectoid.Questions.Q18.Plus

/-! # Completion, trace criterion and inverse limit for a finite étale sequence -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Site Patch

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n + 1))
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] (S : Pair R)
    (hs : ∀ n, Function.Surjective (adicMap S (f n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

omit [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T2Space R] [IsStablyUniform R] in
include hπ in
theorem first_unit : IsPseudoUniformizer (algebraMap R (B 0).obj π) :=
  hπ.map (continuous_algebraMap R _)

abbrev Total :=
  Analytic.Limit (ringMap f) (embedding f S hs) (first_unit (B := B) hπ)

local instance (i : ℕ) : IsUniform (B i).obj := IsStablyUniform.isUniform

theorem criterion (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p (Total f S hs hπ) ↔
      TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap f) := by
  let h := embedding f S hs
  let h₀ := first_unit (B := B) hπ
  exact perfectoid_iff_traceCriterion_any p _ (ringMap f) (Analytic.inclusion _ h h₀)
    (Analytic.closed _ h h₀)
    (fun i j h' a ↦ DFunLike.congr_fun (Analytic.compatible _ h h₀ i j h') a)
    (Analytic.dense _ h h₀)

abbrev pairs (i : ℕ) := pair S (B i)

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsStablyUniform R] in
theorem transition_plus (i j : ℕ) (h : i ≤ j) :
    ∀ a ∈ (pairs (B := B) S i).plus, ringMap f i j h a ∈ (pairs (B := B) S j).plus := by
  rw [← pairMap_ring f S]
  exact (Affinoid.lift S (seq f i j h)).map_mem_plus

abbrev totalPair : Pair (Total f S hs hπ) :=
  Analytic.limitPair (ringMap f) (embedding f S hs) (first_unit (B := B) hπ)
    (pairs (B := B) S) (transition_plus f S)

abbrev projection (i : ℕ) : (pairs (B := B) S i).Hom (totalPair f S hs hπ) :=
  Analytic.stageHom (ringMap f) (embedding f S hs) (first_unit (B := B) hπ)
    (pairs (B := B) S) (transition_plus f S) i

theorem projection_comp (i j : ℕ) (h : i ≤ j) :
    (projection f S hs hπ j).comp (Affinoid.lift S (seq f i j h)) =
      projection f S hs hπ i := by
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, pairMap_ring]
  exact Analytic.compatible (ringMap f) (embedding f S hs) (first_unit (B := B) hπ) i j h

theorem comparison :
    (∃ e : spa (totalPair f S hs hπ).plus ≃ₜ
      {w : ∀ i, spa (pairs (B := B) S i).plus |
        ∀ i j (h : i ≤ j), (Affinoid.lift S (seq f i j h)).spaComap (w j) = w i},
       ∀ y i, (e y).val i = (projection f S hs hπ i).spaComap y) ∧
    (∀ U ∈ spaRationalFamily (totalPair f S hs hπ).plus, ∃ i,
      ∃ V ∈ spaRationalFamily (pairs (B := B) S i).plus,
        (projection f S hs hπ i).spaComap ⁻¹' V = U) := by
  obtain ⟨⟨e, he⟩, hd⟩ := Analytic.plus_comparison (ringMap f) (embedding f S hs)
    (first_unit (B := B) hπ) (pairs (B := B) S) (transition_plus f S)
  have hw (i j : ℕ) (h : i ≤ j) (w : spa (pairs (B := B) S j).plus) :
      (Affinoid.lift S (seq f i j h)).spaComap w =
        spaComap (ringMap f i j h) (embedding f S hs i j h).continuous _ _
          (transition_plus f S i j h) w := by
    apply Subtype.ext
    rw [Pair.Hom.spaComap_val, pairMap_ring, spaComap_val]
  have eq : Analytic.SpaceLimit (ringMap f) (embedding f S hs) (pairs (B := B) S)
      (transition_plus f S) = {w : ∀ i, spa (pairs (B := B) S i).plus |
        ∀ i j (h : i ≤ j), (Affinoid.lift S (seq f i j h)).spaComap (w j) = w i} := by
    simp only [Analytic.SpaceLimit, hw]
  exact ⟨⟨e.trans (Homeomorph.setCongr eq), he⟩, hd⟩

end ScottishEighteen.Affinoid.Successive
end
