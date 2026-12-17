module

public import LocalPerfectoid.Questions.Q39.MayerVietoris
public import LocalPerfectoid.Questions.Q39.Laurent

/-!
# Positive sheaf cohomology on a Tate spectrum

The rational trees of Question 9 refine the neighbourhoods on which an
ordinary sheaf cohomology class vanishes. Thus the only analytic input
needed for torsion is a section-level splitting after a power, on each
Laurent cut. In particular the geometric spectrum may be empty.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Mayer

open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
open TauCeti.ValuationSpectrum ScottishNine.LaurentTree

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (P : PairOfDefinition A) {Aplus : Subring A}

/-- Rational subsets with open numerator ideal. -/
def Basic (U : Opens ↥(spa Aplus)) :=
  ∃ p : P.Presentation, Admissible p ∧ opens Aplus p = U

/-- A cut at an internal vertex of a rational refinement tree. -/
def LaurentPair (U V : Opens ↥(spa Aplus)) :=
  ∃ (p : P.Presentation) (c : Aˣ) (a b : A),
    Admissible p ∧ b ∣ p.den ∧ Lower Aplus p c b ∧
      opens Aplus (branch p c a b) = U ∧ opens Aplus (branch p c b a) = V

/-- Binary descent on every rational domain. The auxiliary bottom open
keeps the covering family nonempty even for an empty domain. -/
theorem rational_refinement :
    Refines (Basic P (Aplus := Aplus)) (LaurentPair P) := by
  rintro W ⟨p, hp, rfl⟩ Q h₀ hl hd
  let ι := {U : Opens ↥(spa Aplus) // ∀ V ≤ U, Q V}
  have : Nonempty ι := ⟨⟨⊥, fun V h ↦ (le_bot_iff.mp h).symm ▸ h₀⟩⟩
  let cover : ι → Set (spa Aplus) := fun U ↦ U.val
  have hcov : domain Aplus p ⊆ ⋃ i, cover i := by
    intro x hx
    obtain ⟨U, hu, he⟩ := hl x ((mem_opens Aplus x p).mpr hx)
    exact Set.mem_iUnion.mpr ⟨⟨U, he⟩, hu⟩
  refine descent Aplus cover hp (fun U ↦ U.val.isOpen) hcov
    (fun q ↦ Q (opens Aplus q)) ?_ ?_
  · intro q c a b hq hb hlo hu hv _
    rw [← Laurent.opens_union P hlo a]
    exact hd _ _ ⟨q, c, a, b, hq, hb, hlo, rfl, rfl⟩
      ⟨_, admissible_overlap hq c a b, Laurent.opens_overlap P q c a b⟩ hu hv
  · intro q _ _ i hi
    exact i.property (opens Aplus q) (fun x hx ↦ hi ((mem_opens _ _ _).mp hx))

omit [IsTopologicalRing A] [IsTateRing A] in
theorem basic_top : Basic P (⊤ : Opens ↥(spa Aplus)) := by
  refine ⟨Presentation.trivial P, admissible_trivial P, ?_⟩
  ext x
  rw [SetLike.mem_coe, mem_opens, domain_trivial]
  exact iff_of_true (Set.mem_univ x) trivial

/-- Every positive-degree class is killed by some power of the coefficient
endomorphism. The conclusion is in Mathlib's ordinary sheaf cohomology. -/
theorem spa_torsion
    {F : Sheaf (Opens.grothendieckTopology ↥(spa Aplus)) AddCommGrpCat.{u}}
    (s : F ⟶ F)
    (hc : ∀ (p : P.Presentation) (c : Aˣ) (a b : A), Admissible p → b ∣ p.den →
      Lower Aplus p c b → SplitSections s (opens Aplus (branch p c a b))
      (opens Aplus (branch p c b a)))
    (k : ℕ) (z : F.H (k + 1)) : ∃ n : ℕ, (Sheaf.H.map s (k + 1))^[n] z = 0 := by
  refine torsion s (rational_refinement P) ?_ (basic_top P) k z
  rintro _ _ ⟨p, c, a, b, hp, hb, hl, rfl, rfl⟩
  exact hc p c a b hp hb hl

end ScottishThirtyNine.Mayer
end
