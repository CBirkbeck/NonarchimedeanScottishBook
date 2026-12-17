module
public import LocalPerfectoid.Questions.Q25.WindowDensity

/-! # Compatible pair maps from a window tower to its perfectoid chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde Varying OpensTower

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}
  (c : PerfectPathChart F p) (V : Opens X) (a : ℕ → AffineOpen X)
  (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})
  (hc : Set.range c.u = {t | t.val 0 ∈ V})
  (ht : ∀ n, Set.range ((a (n + 1)).j ≫ F).base ⊆ Set.range (a n).j.base)

local notation "φ" => OpensTower.step (fun i ↦ AffineOpen.S (a i)) (fun i ↦ AffineOpen.Q (a i))
  (fun i ↦ AffineOpen.hQ (a i)) F (fun i ↦ AffineOpen.j (a i)) (fun i ↦ AffineOpen.hj (a i)) ht
local notation "H" => c.hS.isSheaf c.Q c.hQ

include ha hc in
theorem PerfectPathChart.window_pairs :
    ∃ ψ : ∀ i, (a i).S.Hom c.S,
      (∀ i k h, (ψ k).toRingHom.comp (OpensTower.σ (fun j ↦ (a j).S) φ i k h) =
        (ψ i).toRingHom) ∧
      Dense (⋃ i, Set.range (ψ i).toRingHom) ∧
      ∀ x i, (c.u x).val i = (a i).j.base ((ψ i).spaComap x) := by
  obtain ⟨w, hw, hd⟩ := c.window_lifts V a ha hc
  let ψ (i) := presentationLimitHomPairHom (a i).Q c.Q (a i).S c.S (a i).hQ c.hQ (w i)
  have he (i) : presentationLimitPreAdicSpacePairComap (a i).Q c.Q (a i).hQ c.hQ H (ψ i) =
      w i := presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom _ _ _ _ _ _ _ _
  have step_eq (i : ℕ) : (ψ (i + 1)).comp (φ i) = ψ i := by
    have hi := OpensTower.factor (fun i ↦ (a i).S) (fun i ↦ (a i).hS)
      (fun i ↦ (a i).Q) (fun i ↦ (a i).hQ) F (fun i ↦ (a i).j)
      (fun i ↦ (a i).hj) ht i
    rw [transition_step] at hi
    apply (presentationLimitPreAdicSpaceHomEquiv (a i).Q c.Q (a i).S c.S
      (a i).hQ c.hQ H).symm.injective
    rw [presentationLimitPreAdicSpaceHomEquiv_symm_apply,
      presentationLimitPreAdicSpaceHomEquiv_symm_apply]
    rw [presentationLimitPreAdicSpacePairComap_comp _ _ _ _ (a (i + 1)).hQ _
      ((a (i + 1)).hS.isSheaf _ (a (i + 1)).hQ), he, he]
    apply (cancel_mono (a i).j).mp
    rw [Category.assoc, ← hi, ← Category.assoc, hw, hw, c.hc]
  refine ⟨ψ, ?_, c.window_ring_dense a w hd, ?_⟩
  · intro i k h
    unfold OpensTower.σ
    induction h with
    | refl => rw [chain_id, Pair.Hom.toRingHom_id, RingHom.comp_id]
    | step h ih =>
      rw [chain_succ _ _ h, Pair.Hom.toRingHom_comp, ← RingHom.comp_assoc,
        ← Pair.Hom.toRingHom_comp, step_eq, ih]
  · intro x i
    have h := presentationLimitPreAdicSpacePairComap_base_apply (a i).Q c.Q (a i).hQ c.hQ H (ψ i) x
    rw [he] at h
    exact (c.hl x i).trans ((congrArg (fun f ↦ f.base x) (hw i).symm).trans
      (congrArg (a i).j.base h))

end ScottishTwentyFive.Eventual.Rigid
end
