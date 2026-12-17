module
public import LocalPerfectoid.Questions.Q25.AllRanks

/-! # Boundedness, parameters and Frobenius errors on finite-stage paths -/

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

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)

/-- The set of paths through the image of a chart. -/
def pathsOf (w : aff S Q hQ ⟶ Y) : Set (Paths F.base) := Set.range (T.points ∘ w.base)

/-- A nonvanishing section strictly below one on the indicated paths. -/
def ParameterOn (X : PreAdicSpace.{0}) {f : X → X} (M : Set (Paths f)) (i : ℕ) (U : Opens X)
    (d : X.toRingPresheafedSpace.presheaf.obj (op U)) : Prop :=
  ∀ x ∈ M, ∀ hx : x.val i ∈ U,
    ¬ vleAt X U d 0 (x.val i) hx ∧ ¬ vleAt X U 1 d (x.val i) hx

/-- A comparison of finite-stage sections on paths, with a small multiplier
to accommodate higher-rank refinements. -/
def ControlOn (X : PreAdicSpace.{0}) {f : X → X} (M : Set (Paths f)) (i : ℕ) (U : Opens X)
    (π a b : X.toRingPresheafedSpace.presheaf.obj (op U)) : Prop :=
  ∀ x ∈ M, ∀ hx : x.val i ∈ U, ∀ n : ℕ, vleAt X U (π * a ^ n) (b ^ n) (x.val i) hx

variable (w : aff S Q hQ ⟶ Y) (i : ℕ) (U : Opens X)
    (hU : ⊤ ≤ (Opens.map (w ≫ T.level i).base).obj U)
    (a b d : X.toRingPresheafedSpace.presheaf.obj (op U))

local notation "P" => pullToChart S Q hQ (w ≫ T.level i) U hU
local notation "M" => pathsOf S Q hQ T w

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
include hU in
theorem path_mem (z : spa S.plus) : (T.points (w.base z)).val i ∈ U := by
  rw [T.at_level]
  exact hU (Opens.mem_top z)

theorem path_vle (z : spa S.plus) :
    z.val.valuation (P a) ≤ z.val.valuation (P b) ↔
      vleAt X U a b (T.points (w.base z) |>.val i) (path_mem S Q hQ T w i U hU z) := by
  rw [pull_vle]
  have e : (T.points (w.base z)).val i = (w ≫ T.level i).base z := T.at_level _ _
  exact (show ∀ (x y : X) (hx : x ∈ U) (hy : y ∈ U), x = y →
      (vleAt X U a b y hy ↔ vleAt X U a b x hx) from by
        rintro x y hx hy rfl
        exact Iff.rfl) _ _ _ _ e

theorem parameter_iff :
    IsPseudoUniformizer (P d) ↔ ParameterOn X M i U d := by
  rw [parameter_all S]
  have hv (z : spa S.plus) :
      z.val.valuation (P d) ≠ 0 ∧ z.val.valuation (P d) < 1 ↔
        ¬ vleAt X U d 0 (T.points (w.base z) |>.val i) (path_mem S Q hQ T w i U hU z) ∧
        ¬ vleAt X U 1 d (T.points (w.base z) |>.val i) (path_mem S Q hQ T w i U hU z) := by
    rw [← path_vle S Q hQ T w i U hU, ← path_vle S Q hQ T w i U hU, map_zero, map_zero, map_one,
      map_one, not_le, not_le]
    simp only [pos_iff_ne_zero]
  refine ⟨?_, fun h z ↦ (hv z).mpr (h _ ⟨z, rfl⟩ _)⟩
  rintro h _ ⟨z, rfl⟩ _
  exact (hv z).mp (h z)

variable [IsUniform B]

theorem pb_iff : IsPowerBounded (P a) ↔
    ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
      vleAt X U a 1 (T.points (w.base z) |>.val i) (path_mem S Q hQ T w i U hU z) := by
  simp only [pb_rank S, ← path_vle S Q hQ T w i U hU, map_one]

theorem difference_iff (p : ℕ) (hd : IsUnit (P d)) :
    (∃ t : B, IsPowerBounded t ∧ P a - (P b) ^ p = (P d) ^ p * t) ↔
      ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
        vleAt X U (a - b ^ p) (d ^ p) (T.points (w.base z) |>.val i)
          (path_mem S Q hQ T w i U hU z) := by
  simp only [difference_rank S p _ _ _ hd, ← path_vle S Q hQ T w i U hU, map_sub, map_pow]

theorem control_iff (hd : IsPseudoUniformizer (P d)) (hb : IsUnit (P b)) :
    (∃ t : B, IsPowerBounded t ∧ P a = P b * t) ↔ ControlOn X M i U d a b := by
  rw [divisible_all S hd _ _ hb]
  refine ⟨?_, fun h z n ↦ ?_⟩
  · rintro h _ ⟨z, rfl⟩ hx n
    apply (path_vle S Q hQ T w i U hU _ _ z).mp
    rw [map_mul, map_pow, map_pow]
    exact h z n
  · have hh := (path_vle S Q hQ T w i U hU (d * a ^ n) (b ^ n) z).mpr (h _ ⟨z, rfl⟩ _ n)
    rw [map_mul, map_pow, map_pow] at hh
    exact hh

theorem bounded_iff (hd : IsPseudoUniformizer (P d)) :
    IsPowerBounded (P a) ↔ ControlOn X M i U d a 1 := by
  rw [← control_iff S Q hQ T w i U hU a 1 d hd (by rw [map_one]; exact isUnit_one)]
  simp only [map_one, one_mul]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨t, ht, he⟩ ↦ he.symm ▸ ht⟩

theorem precision_iff (p : ℕ) (hd : IsPseudoUniformizer (P d)) :
    (∃ t : B, IsPowerBounded t ∧ P a - (P b) ^ p = (P d) ^ p * t) ↔
      ControlOn X M i U d (a - b ^ p) (d ^ p) := by
  rw [← control_iff S Q hQ T w i U hU (a - b ^ p) (d ^ p) d hd
    (by rw [map_pow]; exact hd.isUnit.pow _), map_sub, map_pow, map_pow]

end ScottishTwentyFive.Eventual.Rigid
end
