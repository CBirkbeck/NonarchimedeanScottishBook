module
public import LocalPerfectoid.Questions.Q25.AffineOpen
public import LocalPerfectoid.Questions.Q25.Cofinal

/-! # Cofinality on a tower of analytic affinoid opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 1800000

open Varying OpensTower

variable {X : PreAdicSpace.{0}} (F : X ⟶ X) (V : Opens X) (a : ℕ → AffineOpen X)
    (ha : ∀ n, Set.range (a n).j.base = {x | (F.base)^[n] x ∈ V})

include ha

theorem affine_next (n : ℕ) : Set.range ((a (n+1)).j ≫ F).base ⊆ Set.range (a n).j.base := by
  rintro _ ⟨y,rfl⟩
  have hx : (a (n+1)).j.base y ∈ Set.range (a (n+1)).j.base := Set.mem_range_self y
  rw [ha,Set.mem_ofPred_eq,Function.iterate_succ_apply] at hx
  rw [ha]
  exact hx

theorem affine_prev (n : ℕ) (x : X) (hx : F.base x ∈ Set.range (a n).j.base) :
    x ∈ Set.range (a (n+1)).j.base := by
  rw [ha] at hx
  rw [ha,Set.mem_ofPred_eq,Function.iterate_succ_apply]
  exact hx

theorem affine_cofinal (n : ℕ) (U : Opens X)
    (hU : ∀ x : Paths F.base, x.val 0 ∈ V → x.val n ∈ U) :
    ∃ k : ℕ, ∀ z, (F.base)^[n+k] z ∈ V → (F.base)^[k] z ∈ U := by
  let j (i) : spa (a i).S.plus → X := (a i).j.base
  let f := OpensTower.step (fun i ↦ (a i).S) (fun i ↦ (a i).Q) (fun i ↦ (a i).hQ) F
    (fun i ↦ (a i).j) (fun i ↦ (a i).hj) (affine_next F V a ha)
  have ht (i) (y : spa (a (i+1)).S.plus) :
      F.base (j (i+1) y) = j i ((f i).spaComap y) := by
    have h := OpensTower.factor (fun i ↦ (a i).S) (fun i ↦ (a i).hS) (fun i ↦ (a i).Q)
      (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j) (fun i ↦ (a i).hj)
      (affine_next F V a ha) i
    rw [transition_step] at h
    apply (congrArg (fun k ↦ k.base y) h).trans
    exact congrArg (j i) (presentationLimitPreAdicSpacePairComap_base_apply (a i).Q
      (a (i+1)).Q (a i).hQ (a (i+1)).hQ
      ((a (i+1)).hS.isSheaf _ (a (i+1)).hQ) (f i) y)
  have h0 : Set.range (j 0) = (V : Set X) := ha 0
  have h := spectral_cofinal F.base j (fun i ↦ (a i).j.isOpenEmbedding)
    (fun i ↦ (f i).spaComap) (fun i ↦ (f i).isSpectralMap_spaComap_of_isTateRing)
    ht (affine_prev F V a ha) n U (fun x hx ↦ hU x (by rwa [h0] at hx))
  rwa [h0] at h

end ScottishTwentyFive.Eventual.Rigid
end
