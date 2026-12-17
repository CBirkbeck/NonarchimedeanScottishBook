module

public import LocalPerfectoid.Questions.Q40.GenericSpace
public import LocalPerfectoid.Questions.Q40.GenericPaths
public import LocalPerfectoid.Shared.AdicFibreSpace

/-! # The affine adic cone of a tower of integral models

All transition and projection maps are morphisms of adic spaces. Their
point maps give the inverse limit topology at arbitrary valuation rank.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open CategoryTheory ScottishFive UniformSpace LocalPerfectoid.Fibres

variable (p : ℕ) {B : ℕ → Type} [∀ i, CommRing (B i)]
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]

local notation "L" => DirectLimit B σ
local notation "D" => Completion (TateModel p L)

theorem stage_bounded (A : Type) [CommRing A] :
    genericPlus p A ≤ powerBoundedSubring (TateModel p A) := by
  rw [show genericPlus p A = _ from (TateModel.pair_ring p A).symm]
  exact (TateModel.pair p A).le_powerBoundedSubring

theorem limit_bounded : completionPlus (genericPlus p L) ≤ powerBoundedSubring D := by
  rw [completionPlus_def]
  exact topologicalClosure_map_coeRingHom_le_powerBoundedSubring (stage_bounded p L)

variable (hs : ∀ i, IsStablyUniform (TateModel p (B i)))
  (hu : IsStablyUniform (Completion (TateModel p (DirectLimit B σ))))

abbrev levelSpace (i : ℕ) := modelSpace (stage_bounded p (B i)) (hs i)
abbrev topSpace := modelSpace (limit_bounded p σ) hu

def pull (i j : ℕ) (h : i ≤ j) : levelSpace p hs j ⟶ levelSpace p hs i :=
  modelMap _ _ _ _ (genericMap p (σ i j h)) (genericMap_continuous p (σ i j h))
    (genericMap_plus p (σ i j h))

def projection (i : ℕ) : topSpace p σ hu ⟶ levelSpace p hs i :=
  modelMap _ _ _ _ (genericLevel p σ i) (genericLevel_continuous p σ i) (genericLevel_plus p σ i)

theorem projection_comp (i j : ℕ) (h : i ≤ j) :
    projection p σ hs hu j ≫ pull p σ hs i j h = projection p σ hs hu i :=
  modelMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (genericLevel_comp p σ i j h)

abbrev points (i : ℕ) := modelPoints (stage_bounded p (B i)) (hs i)

abbrev SpacePaths :=
  {w : ∀ i, (levelSpace p hs i).obj //
    ∀ i j (h : i ≤ j), (pull p σ hs i j h).hom.base (w j) = w i}

def pathComparison :
    SpacePaths p σ hs ≃ₜ {w : ∀ i, spa (genericPlus p (B i)) //
      ∀ i j (h : i ≤ j), genericTransition p σ i j h (w j) = w i} := by
  apply (Homeomorph.piCongrRight (points p hs)).subtype
  intro x
  change (∀ i j (h : i ≤ j), (pull p σ hs i j h).hom.base (x j) = x i) ↔
    ∀ i j (h : i ≤ j), genericTransition p σ i j h (points p hs j (x j)) = points p hs i (x i)
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  rw [← (points p hs i).injective.eq_iff]
  apply iff_of_eq
  exact congrArg (· = points p hs i (x i)) (modelPoints_map (stage_bounded p (B i))
    (stage_bounded p (B j)) (hs i) (hs j) (genericMap p (σ i j h))
    (genericMap_continuous p (σ i j h)) (genericMap_plus p (σ i j h)) (x j))

def coneHomeomorph : (topSpace p σ hu).obj ≃ₜ SpacePaths p σ hs :=
  (modelPoints (limit_bounded p σ) hu).trans
    ((genericPaths p σ).trans (pathComparison p σ hs).symm)

theorem coneHomeomorph_apply (x : (topSpace p σ hu).obj) (i : ℕ) :
    (coneHomeomorph p σ hs hu x).val i = (projection p σ hs hu i).hom.base x := by
  apply (points p hs i).injective
  change (pathComparison p σ hs (coneHomeomorph p σ hs hu x)).val i = _
  unfold coneHomeomorph
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    genericPaths_apply]
  exact (modelPoints_map (stage_bounded p (B i)) (limit_bounded p σ) (hs i) hu
    (genericLevel p σ i) (genericLevel_continuous p σ i) (genericLevel_plus p σ i) x).symm

theorem top_atlas [Fact p.Prime] (h : IsPerfectoidTateRing p D) :
    PerfectoidAtlas (topSpace p σ hu).obj :=
  atlas_of_perfectoid _ (modelSheaf (limit_bounded p σ) hu) h

end ScottishForty.GoodReduction
end
