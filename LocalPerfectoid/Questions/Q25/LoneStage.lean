module
public import LocalPerfectoid.Questions.Q25.Common

/-! # Values of finite-stage sections on a standalone local cone -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

open Opposite

variable {X : PreAdicSpace.{0}} (F : X ⟶ X)
    (L : ℕ → (aff S Q hQ ⟶ X)) (hL : ∀ n, L (n + 1) ≫ F = L n)

local notation "M" => Set.range (familyPath F L hL)
local notation "I" => presentationLimitPreAdicSpaceTopIso Q S.plus
  S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

/-- Stage evaluation needs no global limit. -/
abbrev atStage (r : Stage X M) : r.Sec →+* B :=
  (I).hom.val.comp (familyMap F L hL r)

local notation "φ" => atStage S Q hQ F L hL

def familyValues : Set B := ⋃ r : Stage X M, Set.range (φ r)

local notation "D" => familyValues S Q hQ F L hL

theorem family_dense (hd : Dense (⋃ n, imageSections (L n))) : Dense D := by
  intro b
  have he : (I).hom.val ((I).inv.val b) = b := congrArg (fun g ↦ g.val b) (I).inv_hom_id
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage (I).hom.property) (hd _)
  intro x hx
  obtain ⟨n, U, hU, a, rfl⟩ := Set.mem_iUnion.mp hx
  apply subset_closure
  exact Set.mem_iUnion.mpr ⟨⟨n, U, by rintro _ ⟨z, rfl⟩; exact hU (Opens.mem_top z)⟩, a, rfl⟩

theorem atStage_pull {r s : Stage X M} (h : Restricts F r s) (a : r.Sec) :
    φ s (h.pull a) = φ r a :=
  congrArg (I).hom.val (family_pull F L hL h a)

theorem atStage_extend (r : Stage X M) {x : B} (hx : x ∈ D) :
    ∃ (s : Stage X M) (_ : Restricts F r s) (a : s.Sec), φ s a = x := by
  obtain ⟨u, b, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨s, ⟨h⟩, ⟨k⟩⟩ := stage_directed r u
  exact ⟨s, h, k.pull b, atStage_pull S Q hQ F L hL k b⟩

theorem atStage_vle (r : Stage X M) (a b : r.Sec) (z : spa S.plus) :
    z.val.valuation (φ r a) ≤ z.val.valuation (φ r b) ↔
      vleAt X r.U a b (familyPath F L hL z |>.val r.i) (r.contains _ ⟨z, rfl⟩) :=
  pull_vle S Q hQ (L r.i) r.U (fun y _ ↦ r.contains _ ⟨y, rfl⟩) a b z

theorem atStage_parameter (r : Stage X M) (v : r.Sec) :
    IsPseudoUniformizer (φ r v) ↔ ParameterOn X M r.i r.U v := by
  rw [parameter_all S]
  have hv (z : spa S.plus) :
      z.val.valuation (φ r v) ≠ 0 ∧ z.val.valuation (φ r v) < 1 ↔
        ¬ vleAt X r.U v 0 (familyPath F L hL z |>.val r.i) (r.contains _ ⟨z, rfl⟩) ∧
        ¬ vleAt X r.U 1 v (familyPath F L hL z |>.val r.i) (r.contains _ ⟨z, rfl⟩) := by
    rw [← atStage_vle S Q hQ F L hL r, ← atStage_vle S Q hQ F L hL r,
      map_zero, map_zero, map_one, map_one, not_le, not_le]
    simp only [pos_iff_ne_zero]
  refine ⟨?_, fun h z ↦ (hv z).mpr (h _ ⟨z, rfl⟩ _)⟩
  rintro h _ ⟨z, rfl⟩ _
  exact (hv z).mp (h z)

variable [IsUniform B]

theorem atStage_control (r : Stage X M) (a b v : r.Sec)
    (hv : IsPseudoUniformizer (φ r v)) (hb : IsUnit (φ r b)) :
    (∃ c : B, IsPowerBounded c ∧ φ r a = φ r b * c) ↔ ControlOn X M r.i r.U v a b := by
  rw [divisible_all S hv _ _ hb]
  refine ⟨?_, fun h z n ↦ ?_⟩
  · rintro h _ ⟨z, rfl⟩ hx n
    apply (atStage_vle S Q hQ F L hL r _ _ z).mp
    rw [map_mul, map_pow, map_pow]
    exact h z n
  · have hh := (atStage_vle S Q hQ F L hL r (v * a ^ n) (b ^ n) z).mpr (h _ ⟨z, rfl⟩ _ n)
    rw [map_mul, map_pow, map_pow] at hh
    exact hh

end ScottishTwentyFive.Eventual.Rigid
end
