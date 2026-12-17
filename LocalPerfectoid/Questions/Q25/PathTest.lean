module
public import LocalPerfectoid.Questions.Q25.SmallImages

/-! # A finite-level Frobenius test stated solely on the dynamical system -/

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

open CategoryTheory Opposite

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)
    (w : aff S Q hQ ⟶ Y)

/-- A single choice of a stage and a section there controls all later
approximations. The modulus, input and output of each congruence are
sections of one common open of X, with inequalities only on paths in L. -/
def PathTest (F : X ⟶ X) (L : Set (Paths F.base)) (p : ℕ) : Prop :=
  ∃ (r : Stage X L) (v : r.Sec), ParameterOn X L r.i r.U v ∧
    ControlOn X L r.i r.U v (p : r.Sec) (v ^ p) ∧
    ∀ (s : Stage X L) (h : Restricts F r s) (a : s.Sec),
      ControlOn X L s.i s.U (h.pull v) a 1 →
        ∃ (t : Stage X L) (k : Restricts F s t) (b : t.Sec),
          ControlOn X L t.i t.U (k.pull (h.pull v)) b 1 ∧
          ControlOn X L t.i t.U (k.pull (h.pull v)) (k.pull a - b ^ p) ((k.pull (h.pull v)) ^ p)

local notation "M" => pathsOf S Q hQ T w
local notation "D" => T.levelValues S Q hQ w
local notation "φ" => stageMap S Q hQ T w

variable (p : ℕ)

theorem stage_parameter (r : Stage X M) (v : r.Sec) :
    IsPseudoUniformizer (φ r v) ↔ ParameterOn X M r.i r.U v :=
  parameter_iff S Q hQ T w r.i r.U (on_stage S Q hQ T w r) v

variable [IsUniform B]

theorem stage_bound (r : Stage X M) (v a : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    IsPowerBounded (φ r a) ↔ ControlOn X M r.i r.U v a 1 :=
  bounded_iff S Q hQ T w r.i r.U (on_stage S Q hQ T w r) a v hv

theorem stage_prime (r : Stage X M) (v : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    (∃ c : B, IsPowerBounded c ∧ (p : B) = φ r v ^ p * c) ↔
      ControlOn X M r.i r.U v (p : r.Sec) (v ^ p) := by
  rw [← control_iff S Q hQ T w r.i r.U (on_stage S Q hQ T w r)
    _ _ _ hv (by rw [map_pow]; exact hv.isUnit.pow _), map_natCast, map_pow]

theorem stage_error (r : Stage X M) (v a b : r.Sec) (hv : IsPseudoUniformizer (φ r v)) :
    (∃ c : B, IsPowerBounded c ∧ φ r a - φ r b ^ p = φ r v ^ p * c) ↔
      ControlOn X M r.i r.U v (a - b ^ p) (v ^ p) :=
  precision_iff S Q hQ T w r.i r.U (on_stage S Q hQ T w r) a b v p hv

theorem path_iff_section : PathTest F M p ↔ SectionTest D p := by
  constructor
  · rintro ⟨r, v, hv, hp, hroot⟩
    have hv' := (stage_parameter S Q hQ T w r v).mpr hv
    refine ⟨IsUniform.isBounded_powerBoundedSubring.subset (fun _ hx ↦
      mem_powerBoundedSubring.mpr hx.2), _, stage_mem S Q hQ T w r v, hv',
      S.isRingOfIntegralElements.isPowerBounded_of_mem
        (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hv'.isTopologicallyNilpotent),
      (stage_prime S Q hQ T w p r v hv').mpr hp, ?_⟩
    intro x hx hxb
    obtain ⟨s, h, a, rfl⟩ := stage_extend S Q hQ T w r hx
    have hs : IsPseudoUniformizer (φ s (h.pull v)) := by rw [stage_pull]; exact hv'
    obtain ⟨t, k, b, hb, he⟩ := hroot s h a ((stage_bound S Q hQ T w s _ a hs).mp hxb)
    have ht : IsPseudoUniformizer (φ t (k.pull (h.pull v))) := by rw [stage_pull]; exact hs
    refine ⟨_, stage_mem S Q hQ T w t b, (stage_bound S Q hQ T w t _ b ht).mpr hb, ?_⟩
    have hh := (stage_error S Q hQ T w p t _ _ b ht).mpr he
    rwa [stage_pull, stage_pull, stage_pull] at hh
  rintro ⟨_, x, hx, hv, _, hp, hroot⟩
  obtain ⟨r, v, rfl⟩ := stage_repr S Q hQ T w hx
  refine ⟨r, v, (stage_parameter S Q hQ T w r v).mp hv, (stage_prime S Q hQ T w p r v hv).mp hp, ?_⟩
  intro s h a ha
  have hs : IsPseudoUniformizer (φ s (h.pull v)) := by rw [stage_pull]; exact hv
  obtain ⟨y, hy, hb, he⟩ := hroot _ (stage_mem S Q hQ T w s a)
    ((stage_bound S Q hQ T w s _ a hs).mpr ha)
  obtain ⟨t, k, b, rfl⟩ := stage_extend S Q hQ T w s hy
  have ht : IsPseudoUniformizer (φ t (k.pull (h.pull v))) := by rw [stage_pull]; exact hs
  refine ⟨t, k, b, (stage_bound S Q hQ T w t _ b ht).mp hb,
    (stage_error S Q hQ T w p t _ _ b ht).mp ?_⟩
  rwa [stage_pull, stage_pull, stage_pull]

omit [IsUniform B] in
/-- Uniformity is recovered from the single boundedness clause, even for
a sheafy chart not known to be uniform a priori. -/
theorem path_iff_perfectoid [Fact p.Prime] (hd : Dense (T.images w)) :
    IsBounded (smallImages S Q hQ T w) ∧ PathTest F M p ↔ IsPerfectoidTateRing p B := by
  have hD := level_dense T S Q hQ w hd
  rw [← uniform_iff_small S Q hQ T w hD, section_iff hD]
  constructor
  · rintro ⟨hu, ht⟩
    exact (path_iff_section S Q hQ T w p).mp ht
  intro ht
  have hu := (uniform_dense hD).mpr ht.1
  exact ⟨hu, (path_iff_section S Q hQ T w p).mpr ht⟩

end ScottishTwentyFive.Eventual.Rigid
end
