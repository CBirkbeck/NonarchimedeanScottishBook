module
public import LocalPerfectoid.Questions.Q25.InvariantPaths

/-! # Inverse limits of successive inverse images as open path charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open Function Topology TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open UniformSpace

set_option maxHeartbeats 1800000


variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {Y : ℕ → Type} [∀ n, TopologicalSpace (Y n)] (F : X → X)
    (j : ∀ n, Y n → X)
    (t : ∀ i k : ℕ, i ≤ k → Y k → Y i)

def CompatibleFamily : Set (∀ n, Y n) :=
  {w | ∀ i k (h : i ≤ k), t i k h (w k) = w i}

/-- If the stages lie over successive inverse images of a single open,
the entire inverse limit is open in the path space. -/
theorem varying_paths (hj : ∀ n, IsOpenEmbedding (j n))
    (ht : ∀ n y, F (j (n+1) y) = j n (t n (n+1) (Nat.le_succ _) y))
    (hr : ∀ n x, F x ∈ Set.range (j n) → x ∈ Set.range (j (n+1)))
    (hid : ∀ i y, t i i le_rfl y = y)
    (hc : ∀ i k (h : i ≤ k) y,
      t i (k+1) (Nat.le_succ_of_le h) y = t i k h (t k (k+1) (Nat.le_succ _) y))
    (e : Z ≃ₜ CompatibleFamily t) :
    ∃ u : Z → Paths F, IsOpenEmbedding u ∧
      (∀ x n, (u x).val n = j n ((e x).val n)) ∧
      Set.range u = {x | x.val 0 ∈ Set.range (j 0)} := by
  let u : Z → Paths F := fun z ↦
    ⟨fun n ↦ j n ((e z).val n),fun n ↦ (ht _ _).trans (congrArg _ ((e z).property n (n+1) _))⟩
  have hu : IsEmbedding u := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact (IsEmbedding.piMap (fun n ↦ (hj n).isEmbedding)).comp
      (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have hur : Set.range u = {x | x.val 0 ∈ Set.range (j 0)} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact Set.mem_range_self _
    intro hx
    have h (n : ℕ) : x.val n ∈ Set.range (j n) := by
      induction n with
      | zero => exact hx
      | succ n ih => exact hr n _ (by rw [x.property];exact ih)
    choose y hy using h
    have hs (n : ℕ) : t n (n+1) (Nat.le_succ _) (y (n+1)) = y n :=
      (hj n).injective (by rw [←ht,hy,hy,x.property])
    have hcompat : y ∈ CompatibleFamily t := by
      intro i k hik
      induction k, hik using Nat.le_induction with
      | base => exact hid _ _
      | succ k hik ih => rw [hc _ _ hik,hs,ih]
    refine ⟨e.symm ⟨y,hcompat⟩,Subtype.ext (funext fun i ↦ ?_)⟩
    change j i ((e (e.symm ⟨y,hcompat⟩)).val i) = _
    rw [e.apply_symm_apply]
    exact hy i
  refine ⟨u,⟨hu,?_⟩,fun _ _ ↦ rfl,hur⟩
  rw [hur]
  exact (hj 0).isOpen_range.preimage ((continuous_apply 0).comp continuous_subtypeVal)

end ScottishTwentyFive.Eventual.Rigid
end
