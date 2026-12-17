module
public import LocalPerfectoid.Questions.Q25.VaryingOpens
public import TauCeti.Topology.Spectral.ConstructibleTopology
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MorphismSpectral

/-! # Cofinality of affine path cylinders at finite stages -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology TopologicalSpace
open Rigid CategoryTheory PreAdicSpace

/-- An open containing the entire nth projection of a path cylinder
already contains the projection of a finite stage, without surjectivity
of the transition maps. -/
theorem spectral_cofinal {X : Type} [TopologicalSpace X] (F : X → X)
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, SpectralSpace (Y i)]
    (j : ∀ i, Y i → X) (hj : ∀ i, IsOpenEmbedding (j i))
    (t : ∀ i, Y (i + 1) → Y i) (hs : ∀ i, IsSpectralMap (t i))
    (ht : ∀ i y, F (j (i + 1) y) = j i (t i y))
    (hr : ∀ i x, F x ∈ Set.range (j i) → x ∈ Set.range (j (i + 1)))
    (n : ℕ) (U : Opens X)
    (hU : ∀ x : Paths F, x.val 0 ∈ Set.range (j 0) → x.val n ∈ U) :
    ∃ k : ℕ, ∀ z, F^[n + k] z ∈ Set.range (j 0) → F^[k] z ∈ U := by
  classical
  by_contra! h
  choose z hz hz' using h
  have hi (m : ℕ) (x : X) (hx : F^[m] x ∈ Set.range (j 0)) :
      x ∈ Set.range (j m) := by
    induction m generalizing x with
    | zero => exact hx
    | succ m ih => exact hr m x (ih (F x) (by rwa [Function.iterate_succ_apply] at hx))

  let Z (i) := WithConstructibleTopology (Y i)
  let q (i) : Z i → Y i := WithTopology.ofTopology
  let r (i) : Y i → Z i := WithTopology.toTopology _
  let g (i) : Z (i + 1) → Z i := r i ∘ t i ∘ q (i + 1)
  have hg (i) : Continuous (g i) := (hs i).continuous_withConstructibleTopology
  let C (k : ℕ) : Set (∀ i, Z i) := {y | j n (q n (y n)) ∉ U ∧
    ∀ i, i < k → g i (y (i + 1)) = y i}
  have hc (k) : IsClosed (C k) := by
    have hc' : Continuous (fun y : (∀ i, Z i) ↦ j n (q n (y n))) :=
      (hj n).continuous.comp ((continuous_ofTopology_withConstructibleTopology (Y n)).comp
        (continuous_apply n))
    change IsClosed (((fun y : (∀ i, Z i) ↦ j n (q n (y n))) ⁻¹' (U : Set X)ᶜ) ∩
      {y | ∀ i, i < k → g i (y (i + 1)) = y i})
    refine IsClosed.inter (U.isOpen.isClosed_compl.preimage hc') ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((hg i).comp (continuous_apply (i + 1))) (continuous_apply i)
  have hd : Directed (· ⊇ ·) C := fun i m ↦
    ⟨max i m, fun _ h ↦ ⟨h.1, fun k hk ↦ h.2 k (lt_of_lt_of_le hk (le_max_left _ _))⟩,
      fun _ h ↦ ⟨h.1, fun k hk ↦ h.2 k (lt_of_lt_of_le hk (le_max_right _ _))⟩⟩
  have aux (k i : ℕ) (le : i ≤ n + k) : F^[n + k - i] (z k) ∈ Set.range (j i) := by
    apply hi
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le le]
    exact hz k
  have hn (k) : (C k).Nonempty := by
    let y (i : ℕ) : Y i :=
      if h : i ≤ n + k then (aux k i h).choose else (aux i i (Nat.le_add_left _ _)).choose
    have he (i : ℕ) (h : i ≤ n + k) : j i (y i) = F^[n + k - i] (z k) := by
      unfold y
      rw [dite_eq_left h]
      exact (aux k i h).choose_spec
    refine ⟨fun i ↦ r i (y i), ?_, ?_⟩
    · change j n (y n) ∉ U
      rw [he n (by omega), Nat.add_sub_cancel_left]
      exact hz' k
    · intro i hi'
      change r i (t i (y (i + 1))) = r i (y i)
      apply congrArg (r i)
      apply (hj i).injective
      rw [← ht, he i (by omega), he (i + 1) (by omega), ← Function.iterate_succ_apply' F,
        show (n + k - (i + 1)).succ = n + k - i by omega]
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd hn (fun k ↦ (hc k).isCompact) hc
  have hv := Set.mem_iInter.mp hy
  let x : Paths F := ⟨fun i ↦ j i (q i (y i)), fun i ↦
    (ht i _).trans (congrArg (j i ∘ q i) ((hv (i + 1)).2 i (Nat.lt_succ_self i)))⟩
  exact (hv 0).1 (hU x (Set.mem_range_self _))

end ScottishTwentyFive.Eventual.Varying
end
