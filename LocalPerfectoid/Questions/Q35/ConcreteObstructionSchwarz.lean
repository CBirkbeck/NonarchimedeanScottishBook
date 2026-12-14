module

public import LocalPerfectoid.Questions.Q35.ConcreteObstructionMaximum
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionPaths

/-!
# A Schwarz bound for the pair of glued polynomial discs

If the difference between bounded functions on the two branches
vanishes at all the glued points, at the origin its norm is at most
the product of the distances to those points. The proof uses real
seminorms and counts roots on radial paths.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.Branch

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {A : Type} [CommRing A] [TopologicalSpace A] {u : Aˣ} {w : A} {π : K}

theorem schwarz (d : Branch u w π) (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1)
    (h : DiscSpace K → ℝ) (hh : Profile (‖π‖ ^ d.S.card) h)
    (hz : ∀ a ∈ d.S, ∀ ha : ‖a‖ ≤ 1, h (classical a ha) = ‖π‖ ^ d.S.card) :
    h (classical (0:K) (by simp)) ≤ ‖π‖ ^ d.S.card := by
  have he := pow_pos hp d.S.card
  obtain ⟨g,F,hg,hg0⟩ := Paths.has_slopes he h hh
  rw [← hg0]
  apply hg.schwarz_bound he d.S hp hp' _ _ _ rfl
  · intro a ha b hb hab
    rw [dist_eq_norm, d.sep a ha b hb hab]
  · exact fun b hb ↦ (d.size b hb).le
  · intro b hb
    have hb' := (d.size b hb).trans_le hp'.le
    rw [hg0 b hb',hz b hb hb']

end LocalPerfectoid.ScottishBook.Obstruction.Branch
