module
public import LocalPerfectoid.Questions.Q25.PathsExist

/-! # Cylinders in analytic path spaces -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

/-- In the path space, cylinders on one arbitrarily late level form a basis. -/
theorem path_cylinder {X : Type} [TopologicalSpace X] (F : X → X) (hF : Continuous F)
    (z : Paths F) (O : Opens (Paths F)) (ho : z ∈ O) (N : ℕ) :
    ∃ n ≥ N, ∃ U : Opens X, z.val n ∈ U ∧ ∀ t : Paths F, t.val n ∈ U → t ∈ O := by
  obtain ⟨s, hs, he⟩ := isOpen_induced_iff.mp O.isOpen
  have hz : z.val ∈ s := show z ∈ Subtype.val ⁻¹' s by rw [he]; exact ho
  obtain ⟨I, V, hV, hI⟩ := isOpen_pi_iff.mp hs _ hz
  let n := max N (I.sup id)
  have hi (i) (h : i ∈ I) : i ≤ n := le_trans (Finset.le_sup (f := id) h) (le_max_right _ _)
  let U := ⋂ i ∈ I, F^[n - i] ⁻¹' V i
  have hu : IsOpen U :=
    I.finite_toSet.isOpen_biInter fun i h ↦ (hV i h).1.preimage (hF.iterate _)
  refine ⟨n, le_max_left _ _, ⟨U, hu⟩, Set.mem_iInter₂.mpr ?_, ?_⟩
  · intro i h
    exact show F^[n - i] (z.val n) ∈ V i by rw [rewind F z i n (hi i h)]; exact (hV i h).2
  · intro t ht
    have hs' : t.val ∈ s := by
      apply hI
      intro i h
      have ht' : F^[n - i] (t.val n) ∈ V i := Set.mem_iInter₂.mp (show t.val n ∈ U from ht) i h
      rwa [rewind F t i n (hi i h)] at ht'
    exact show t ∈ (O : Set (Paths F)) by rw [← he]; exact hs'

variable {X : PreAdicSpace.{0}} {F : X ⟶ X}

/-- An open whose full inverse images under every iterate are analytic affinoids. -/
def AffinePreimages (F : X ⟶ X) (V : Opens X) : Prop :=
  ∀ n : ℕ, ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
      (R : Pair A) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition A) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ X), IsOpenImmersion w ∧ Set.range w.base = {x | (F.base)^[n] x ∈ V}

theorem path_at_zero (z : Paths F.base) (n : ℕ) : (F.base)^[n] (z.val n) = z.val 0 := by
  simpa only [Nat.sub_zero] using rewind F.base z 0 n (Nat.zero_le n)

end ScottishTwentyFive.Eventual.Rigid
end
