module
public import LocalPerfectoid.Questions.Q25.FiniteRoots
public import LocalPerfectoid.Questions.Q25.VaryingPlus
public import LocalPerfectoid.Questions.Q25.ShiftWindow
public import LocalPerfectoid.Questions.Q25.WindowPair

/-! # A ring test on full affinoid inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

open OpensTower

variable (F : X ⟶ X) (V : Opens X) (a : ℕ → AffineOpen X)
    (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})

/-- Actual pullbacks on the affinoids above V, in the direction of increasing level. -/
abbrev windowStep := OpensTower.step (fun i ↦ (a i).S) (fun i ↦ (a i).Q)
  (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j) (fun i ↦ (a i).hj) (affine_next F V a ha)

local notation "P" => (fun i ↦ AffineOpen.S (a i))
local notation "φ" => windowStep F V a ha
local notation "τ" => OpensTower.σ P φ
local notation "κ" => OpensTower.cont P φ
local notation "δ" => OpensTower.plus P φ

def WindowRoots (v : (a 0).B) (p : ℕ) : Prop := FiniteRoots P τ v p

variable {v : (a 0).B} (hv : IsPseudoUniformizer v) (p : ℕ) [Fact p.Prime]

local notation "B₀" => Limit P τ κ δ hv
local notation "R" => limitPair P τ κ δ hv

include ha hv in
theorem chart_of_completion [IsPerfectoidTateRing p B₀] :
    ChartOn F p V 0 := by
  have ht := OpensTower.factor P (fun i ↦ (a i).hS) (fun i ↦ (a i).Q)
    (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j) (fun i ↦ (a i).hj) (affine_next F V a ha)
  obtain ⟨hR, Q, hQ, L, u, hL, hu, hl, hd, he⟩ := adic_chart P τ κ δ hv
    (fun i ↦ (a i).hS) (fun i ↦ (a i).Q) (fun i ↦ (a i).hQ) F
    (fun i ↦ (a i).j) (fun i ↦ (a i).hj) ht (affine_prev F V a ha) p
  let c : PerfectPathChart F p := {
    B := B₀, S := R, hS := hR, Q := Q, hQ := hQ, L := L, hc := hL,
    u := u, hu := hu, hl := hl, hd := hd }
  refine ⟨c, ?_⟩
  rw [ha] at he
  exact he

/-- The chart is determined by its paths, even if the independently
constructed completion was not known to be sheafy. -/
theorem completion_of_chart (h : ChartOn F p V 0) :
    IsPerfectoidTateRing p B₀ := by
  obtain ⟨c, he⟩ := h
  obtain ⟨ψ, hψ, hD, hψ'⟩ := c.window_pairs V a ha he (affine_next F V a ha)
  let J : ∀ i, spa (a i).S.plus → X := fun i ↦ (a i).j.base
  have ht := OpensTower.factor P (fun i ↦ (a i).hS) (fun i ↦ (a i).Q)
    (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j) (fun i ↦ (a i).hj) (affine_next F V a ha)
  have hm (n y) : F.base (J (n + 1) y) = J n
      ((transitionHom P τ κ δ n (n + 1) (Nat.le_succ _)).spaComap y) := by
    apply (congrArg (fun f ↦ f.base y) (ht n)).trans
    exact congrArg (J n) (presentationLimitPreAdicSpacePairComap_base_apply
      (a n).Q (a (n + 1)).Q (a n).hQ (a (n + 1)).hQ ((a (n + 1)).hS.isSheaf _ (a (n + 1)).hQ)
      (transitionHom P τ κ δ n (n + 1) (Nat.le_succ _)) y)
  obtain ⟨u, _, hu, hr⟩ := open_paths P τ κ δ hv F.base J
    (fun i ↦ (a i).j.isOpenEmbedding) hm (affine_prev F V a ha)
  unfold J at hr
  erw [ha 0] at hr
  have hru : Set.range c.u = Set.range u := he.trans hr.symm
  have : IsUniform B₀ := isUniform_completion_iff.mpr inferInstance
  apply varying_perfect c.S R P τ ψ (stageHom P τ κ δ hv) p hψ
    (compatible P τ κ δ hv) hD (dense P τ κ δ hv)
  intro i
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hru.le (Set.mem_range_self x)
    refine ⟨y, (a i).j.isOpenEmbedding.injective ?_⟩
    exact (hu y i).symm.trans ((congrArg (fun t ↦ t.val i) hy).trans (hψ' x i))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hru.ge (Set.mem_range_self x)
    refine ⟨y, (a i).j.isOpenEmbedding.injective ?_⟩
    exact (hψ' y i).symm.trans ((congrArg (fun t ↦ t.val i) hy).trans (hu x i))

include hv in
theorem chart_iff_finite (hd : ∃ d ∈ (a 0).S.plus, (p : (a 0).B) = v ^ p * d) (n : ℕ) :
    ChartOn F p V n ↔ WindowRoots F V a ha v p := by
  rw [chart_on_iff]
  refine Iff.trans ⟨completion_of_chart F V a ha hv p, fun _ ↦ chart_of_completion F V a ha hv p⟩ ?_
  exact perfectoid_iff_finite P τ κ δ hv p hd

end ScottishTwentyFive.Eventual.Rigid
end
