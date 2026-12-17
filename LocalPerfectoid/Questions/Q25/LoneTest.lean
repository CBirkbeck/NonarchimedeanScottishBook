module
public import LocalPerfectoid.Questions.Q25.LoneStage
public import LocalPerfectoid.Questions.Q25.PathTest

/-! # Intrinsic power tests on individual charts of the path space -/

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

local notation "φ" => atStage S Q hQ F L hL
local notation "D" => familyValues S Q hQ F L hL

variable [IsUniform B] (p : ℕ)

theorem atStage_bound (r : Stage X M) (v a : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    IsPowerBounded (φ r a) ↔ ControlOn X M r.i r.U v a 1 := by
  rw [← atStage_control S Q hQ F L hL r a 1 v hv (by rw [map_one]; exact isUnit_one)]
  simp only [map_one, one_mul]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨t, ht, he⟩ ↦ he.symm ▸ ht⟩

theorem atStage_prime (r : Stage X M) (v : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    (∃ c : B, IsPowerBounded c ∧ (p : B) = φ r v ^ p * c) ↔
      ControlOn X M r.i r.U v (p : r.Sec) (v ^ p) := by
  rw [← atStage_control S Q hQ F L hL r _ _ _ hv
    (by rw [map_pow]; exact hv.isUnit.pow _), map_natCast, map_pow]

theorem atStage_error (r : Stage X M) (v a b : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    (∃ c : B, IsPowerBounded c ∧ φ r a - φ r b ^ p = φ r v ^ p * c) ↔
      ControlOn X M r.i r.U v (a - b ^ p) (v ^ p) := by
  rw [← atStage_control S Q hQ F L hL r _ _ _ hv
    (by rw [map_pow]; exact hv.isUnit.pow _), map_sub, map_pow, map_pow]

theorem lone_iff_section : PathTest F M p ↔ SectionTest D p := by
  constructor
  · rintro ⟨r, v, hv, hp, hroot⟩
    have hv' := (atStage_parameter S Q hQ F L hL r v).mpr hv
    refine ⟨IsUniform.isBounded_powerBoundedSubring.subset (fun _ hx ↦
      mem_powerBoundedSubring.mpr hx.2), _, Set.mem_iUnion.mpr ⟨r, v, rfl⟩, hv',
      S.isRingOfIntegralElements.isPowerBounded_of_mem
        (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hv'.isTopologicallyNilpotent),
      (atStage_prime S Q hQ F L hL p r v hv').mpr hp, ?_⟩
    intro x hx hxb
    obtain ⟨s, h, a, rfl⟩ := atStage_extend S Q hQ F L hL r hx
    have hs : IsPseudoUniformizer (φ s (h.pull v)) := by rw [atStage_pull]; exact hv'
    obtain ⟨t, k, b, hb, he⟩ := hroot s h a ((atStage_bound S Q hQ F L hL s _ a hs).mp hxb)
    have ht : IsPseudoUniformizer (φ t (k.pull (h.pull v))) := by rw [atStage_pull]; exact hs
    refine ⟨_, Set.mem_iUnion.mpr ⟨t, b, rfl⟩, (atStage_bound S Q hQ F L hL t _ b ht).mpr hb, ?_⟩
    have hh := (atStage_error S Q hQ F L hL p t _ _ b ht).mpr he
    rwa [atStage_pull, atStage_pull, atStage_pull] at hh
  rintro ⟨_, x, hx, hv, _, hp, hroot⟩
  obtain ⟨r, v, rfl⟩ := Set.mem_iUnion.mp hx
  refine ⟨r, v, (atStage_parameter S Q hQ F L hL r v).mp hv,
    (atStage_prime S Q hQ F L hL p r v hv).mp hp, ?_⟩
  intro s h a ha
  have hs : IsPseudoUniformizer (φ s (h.pull v)) := by rw [atStage_pull]; exact hv
  obtain ⟨y, hy, hb, he⟩ := hroot _ (Set.mem_iUnion.mpr ⟨s, a, rfl⟩)
    ((atStage_bound S Q hQ F L hL s _ a hs).mpr ha)
  obtain ⟨t, k, b, rfl⟩ := atStage_extend S Q hQ F L hL s hy
  have ht : IsPseudoUniformizer (φ t (k.pull (h.pull v))) := by rw [atStage_pull]; exact hs
  refine ⟨t, k, b, (atStage_bound S Q hQ F L hL t _ b ht).mp hb,
    (atStage_error S Q hQ F L hL p t _ _ b ht).mp ?_⟩
  rwa [atStage_pull, atStage_pull, atStage_pull]

include hL in
/-- The chart needs neither a global cone nor an embedding into a pre-existing
limit. The path map is not required to be injective. -/
theorem lone_path_iff (u : aff S Q hQ → Paths F.base)
    (hu : ∀ z n, (u z).val n = (L n).base z) (p : ℕ) [Fact p.Prime]
    (hd : Dense (⋃ n, imageSections (L n))) :
    PathTest F (Set.range u) p ↔ IsPerfectoidTateRing p B := by
  have he : u = familyPath F L hL := funext fun z ↦ Subtype.ext (funext (hu z))
  rw [he, lone_iff_section S Q hQ F L hL p, section_iff (family_dense S Q hQ F L hL hd)]

end ScottishTwentyFive.Eventual.Rigid
end
