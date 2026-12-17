module
public import LocalPerfectoid.Questions.Q25.VaryingCompletion

/-! # Open path maps for completed towers of inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology Filter UniformSpace
open Rigid

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- The chart on the completed tower covers exactly the paths whose first
point lies in the chosen starting open. No finite or surjective hypothesis
on the transition maps is used for this comparison. -/
theorem open_paths {X : Type} [TopologicalSpace X] (F : X → X)
    (j : ∀ i, spa (S i).plus → X) (hj : ∀ i, IsOpenEmbedding (j i))
    (ht : ∀ n y, F (j (n + 1) y) = j n
      ((transitionHom S σ hc hp n (n + 1) (Nat.le_succ _)).spaComap y))
    (hr : ∀ n x, F x ∈ Set.range (j n) → x ∈ Set.range (j (n + 1))) :
    ∃ u : spa (limitPair S σ hc hp hπ).plus → Paths F, IsOpenEmbedding u ∧
      (∀ x n, (u x).val n = j n ((stageHom S σ hc hp hπ n).spaComap x)) ∧
      Set.range u = {x | x.val 0 ∈ Set.range (j 0)} := by
  obtain ⟨e, he⟩ := comparison S σ hc hp hπ
  have hid (i y) : transitions S σ hc hp i i le_rfl y = y := by
    apply Subtype.ext
    rw [transitions, spaComap_val,
      show σ i i le_rfl = RingHom.id _ from RingHom.ext (fun x ↦ DirectedSystem.map_self' σ x),
      ValuationSpectrum.comap_id]
    rfl
  have hcomp (i k : ℕ) (h : i ≤ k) (y : spa (S (k + 1)).plus) :
      transitions S σ hc hp i (k + 1) (Nat.le_succ_of_le h) y =
        transitions S σ hc hp i k h (transitions S σ hc hp k (k + 1) (Nat.le_succ _) y) := by
    apply Subtype.ext
    have heq : (σ k (k + 1) (Nat.le_succ k)).comp (σ i k h) =
        σ i (k + 1) (Nat.le_succ_of_le h) :=
      RingHom.ext (DirectedSystem.map_map' σ h (Nat.le_succ _))
    simp only [transitions, spaComap_val, ValuationSpectrum.comap_comap, heq]
  have ht' (n : ℕ) (y : spa (S (n + 1)).plus) :
      F (j (n + 1) y) = j n (transitions S σ hc hp n (n + 1) (Nat.le_succ _) y) := by
    rw [ht]
    apply congrArg (j n)
    apply Subtype.ext
    rw [Pair.Hom.spaComap_val, transitions, spaComap_val]
    rfl
  obtain ⟨u, hu, he', hur⟩ := varying_paths F j (transitions S σ hc hp) hj ht' hr hid hcomp e
  exact ⟨u, hu, fun x n ↦ (he' x n).trans (congrArg (j n) (he x n)), hur⟩

end ScottishTwentyFive.Eventual.Varying
end
