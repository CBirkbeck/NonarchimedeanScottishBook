module
public import LocalPerfectoid.Questions.Q25.AffineTower
public import LocalPerfectoid.Questions.Q25.LocalExistence

/-! # Compactness for path spaces of affinoid pullbacks -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

open Varying OpensTower

variable {X : PreAdicSpace.{0}}

theorem finite_affine_cover (hX : HasAffineCharts X) [CompactSpace X] :
    ∃ s : Finset (AffineOpen X), ∀ x : X, ∃ b ∈ s, x ∈ b.U := by
  have hu : Set.univ ⊆ ⋃ b : AffineOpen X, (b.U : Set X) := by
    intro x _
    obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, j, hj, hx⟩ := hX x
    exact Set.mem_iUnion.mpr
      ⟨{ B := B, S := S, hS := hS, Q := Q, hQ := hQ, j := j, hj := hj }, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun b ↦ b.U.isOpen) hu
  refine ⟨s, fun x ↦ ?_⟩
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨b, hb, hx⟩

/-- A cylinder with affinoid inverse images is compact, regardless
of whether its completed limit ring is sheafy or perfectoid. -/
theorem compact_affine_cylinder (F : X ⟶ X) (V : Opens X) (hV : AffinePreimages F V) :
    IsCompact {x : Paths F.base | x.val 0 ∈ V} := by
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  let S (i) := (a i).S
  let j (i) : spa (S i).plus → X := (a i).j.base
  let f := OpensTower.step S (fun i ↦ (a i).Q) (fun i ↦ (a i).hQ) F
    (fun i ↦ (a i).j) (fun i ↦ (a i).hj) (affine_next F V a ha)
  have ht (i) (y : spa (S (i + 1)).plus) :
      F.base (j (i + 1) y) = j i ((transitionHom S (σ S f) (cont S f) (plus S f)
        i (i + 1) (Nat.le_succ _)).spaComap y) := by
    have h := OpensTower.factor S (fun i ↦ (a i).hS) (fun i ↦ (a i).Q)
      (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j) (fun i ↦ (a i).hj)
      (affine_next F V a ha) i
    apply (congrArg (fun k ↦ k.base y) h).trans
    exact congrArg (j i) (presentationLimitPreAdicSpacePairComap_base_apply (a i).Q
      (a (i + 1)).Q (a i).hQ (a (i + 1)).hQ
      ((a (i + 1)).hS.isSheaf _ (a (i + 1)).hQ) _ y)
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := (a 0).B)
  obtain ⟨u, hu, _, hr⟩ := open_paths S (σ S f) (cont S f) (plus S f) hπ F.base j
    (fun i ↦ (a i).j.isOpenEmbedding) ht (affine_prev F V a ha)
  rw [show Set.range (j 0) = (V : Set X) from ha 0] at hr
  exact hr ▸ isCompact_range hu.continuous

theorem paths_compact (F : X ⟶ X) (hX : HasAffineCharts X) (hf : AffinePullback F)
    [CompactSpace X] : CompactSpace (Paths F.base) := by
  obtain ⟨s, hs⟩ := finite_affine_cover hX
  let C (b : s) := {x : Paths F.base | x.val 0 ∈ b.val.U}
  have hc (b) : IsCompact (C b) := compact_affine_cylinder F _ (hf.preimages b.val)
  have h : (⋃ b, C b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨b, hb, hx⟩ := hs (x.val 0)
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩
  exact ⟨h ▸ isCompact_iUnion hc⟩

end ScottishTwentyFive.Eventual.Rigid
end
