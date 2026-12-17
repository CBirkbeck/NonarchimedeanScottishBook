module
public import LocalPerfectoid.Questions.Q25.Window

/-! # Approximation by sections of the full tower over a window -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}
  (c : PerfectPathChart F p)

theorem PerfectPathChart.advance (i k : ℕ) :
    c.L (i + k) ≫ iterateMap F k = c.L i := by
  induction k with
  | zero => rw [iterateMap, Category.comp_id, Nat.add_zero]
  | succ k ih => rw [iterateMap, ← Category.assoc, Nat.add_succ, c.hc, ih]

/-- If opens around the projection contain a sufficiently late image of the
restricted tower, ambient finite-level approximation uses only global sections
of that tower. -/
theorem PerfectPathChart.dense_of_cofinal (J : ℕ → PreAdicSpace.{0}) (j : ∀ i, J i ⟶ X)
    (w : ∀ i, c.A ⟶ J i) (hw : ∀ i, w i ≫ j i = c.L i)
    (h : ∀ (i : ℕ) (U : Opens X), Set.range (c.L i).base ⊆ (U : Set X) →
      ∃ k : ℕ, ∀ y : J (i + k), (F.base)^[k] ((j (i + k)).base y) ∈ U) :
    Dense (⋃ i, Set.range (w i).appTop) := by
  apply c.hd.mono
  intro b hb
  obtain ⟨i, U, hU, a, rfl⟩ := Set.mem_iUnion.mp hb
  have hr : Set.range (c.L i).base ⊆ (U : Set X) := by
    rintro _ ⟨x, rfl⟩
    exact hU (show x ∈ ⊤ from trivial)
  obtain ⟨k, hk⟩ := h i U hr
  let l := j (i + k) ≫ iterateMap F k
  have hl : ⊤ ≤ (Opens.map l.base).obj U := by
    intro y _
    change (iterateMap F k).base ((j (i + k)).base y) ∈ U
    rw [iterate_base]
    exact hk y
  have he : w (i + k) ≫ l = c.L i := by
    unfold l
    rw [← Category.assoc, hw, c.advance]
  have he' : ∀ (g : c.A ⟶ X) (_e : g = c.L i) (v : ⊤ ≤ (Opens.map g.base).obj U),
      induced g U v a = induced (c.L i) U hU a := by
    intro g e v
    subst g
    rfl
  refine Set.mem_iUnion.mpr ⟨i + k, induced l U hl a, ?_⟩
  have h' : ⊤ ≤ (Opens.map (w (i + k) ≫ l).base).obj U := by rw [he]; exact hU
  exact (appTop_induced _ l U hl h' a).trans (he' _ he h')

end ScottishTwentyFive.Eventual.Rigid
end
