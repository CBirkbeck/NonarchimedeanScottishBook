module

public import LocalPerfectoid.Questions.Q16.ProOpen
public import LocalPerfectoid.Questions.Q16.ProAgreement

/-! # The sheaf of the twisted adic action on the pro-étale site

We compare invariance on a glued space and equality on the closed
profinite probes using descent on open and on closed covers.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.PreAdicSpace.IsOpenImmersion CategoryTheory
open ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {Y : Sheaf (proTopology p) (Type 1)} (I : Sys)

theorem pro_action_pushout :
    IsPushout ((pSpace p).map (j F p I)) ((pSpace p).map (k F p I))
      ((pSpace p).map (sheet F p I false)) ((pSpace p).map (sheet F p I true)) := by
  refine pro_open_pushout p (OpenGlue.pb _ _) ?_
  intro x
  obtain ⟨i, y, hy⟩ := OpenGlue.cover (j F p I) (k F p I) x
  cases i
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

theorem pro_overlap_iff (u : (pSpace p).obj (chart F p Double) ⟶ Y) :
    (pSpace p).map (j F p I) ≫ u = (pSpace p).map (k F p I) ≫ u ↔ proSwaps p F I u := by
  constructor
  · intro h X g hg
    let w : X.space ⟶ chart F p Double := g
    have hw : Set.range w.hom.base ⊆ Set.range (j F p I).hom.base := by
      rw [j, AdicSpace.range_ofRestrict]
      rintro _ ⟨z, rfl⟩
      exact hg z
    let t : X.space ⟶ (chart F p Double).restrict (overlap F p I) :=
      ObjectProperty.homMk (lift _ _ hw)
    have ht : t ≫ j F p I = w := ObjectProperty.hom_ext _ (lift_fac _ _ hw)
    change (pSpace p).map w ≫ u = (pSpace p).map (w ≫ ProfiniteChart.map F p swap) ≫ u
    rw [← ht, Category.assoc, (pSpace p).map_comp, (pSpace p).map_comp,
      Category.assoc, Category.assoc, h]
    rfl
  · intro h
    refine pro_space_ext p _ _ ?_
    intro X t
    let g : X ⟶ profinite p F Double := show X.space ⟶ chart F p Double from t ≫ j F p I
    have hg (z) : Twisted.coord (coord p F g z) ∈ OpenGlue.locus I := by
      change (j F p I).hom.base (t.hom.base z) ∈ overlap F p I
      rw [j, AdicSpace.ofRestrict_base_apply]
      exact (t.hom.base z).property
    rw [← Category.assoc, ← Category.assoc, ← (pSpace p).map_comp, ← (pSpace p).map_comp,
      k, ← Category.assoc]
    exact h X g hg

theorem pro_overlap_agreement (hI : SupportIdeal I) (u : (pSpace p).obj (chart F p Double) ⟶ Y) :
    (pSpace p).map (j F p I) ≫ u = (pSpace p).map (k F p I) ≫ u ↔
      I ⊆ agreement (c (J := proTopology p) p F) (proLeft p F u) (proRight p F u) :=
  (pro_overlap_iff p F I u).trans
    ⟨pro_agreement_of_swaps p F I hI u, pro_swaps_of_agreement p F I hI u⟩

section
variable (hI : SupportIdeal I) (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false)

abbrev pGluing := gluing p F (J := proTopology p) (pro_le_v p) I hI

include hl hr

/-- The interchange of the two copies of the glued adic space has
the computed effective quotient after passage to pro-étale sheaves. -/
theorem pro_quotient :
    ∃ q : (pSpace p).obj (actionSpace F p I) ⟶ (pGluing p F I hI).Q,
      UniversalQuotient (fun _ ↦ True) ((pSpace p).map σ) q ∧
      (pMap p (embed p F left) ≫ (pSpace p).map (sheet F p I false)) ≫ q =
        (pGluing p F I hI).left ∧
      (pMap p (embed p F right) ≫ (pSpace p).map (sheet F p I false)) ≫ q =
        (pGluing p F I hI).right := by
  let Q := pGluing p F I hI
  have he : pMap p (inc p F ∅) ≫ Q.left = pMap p (inc p F ∅) ≫ Q.right :=
    Q.kernel.ge (hI.fin Set.finite_empty)
  obtain ⟨u, ⟨hu, hv⟩, _⟩ := pro_double_extend p F Q.left Q.right he
  have h₁ : (pSpace p).map (sheet F p I false) ≫ (pSpace p).map σ =
      (pSpace p).map (sheet F p I true) := by rw [← (pSpace p).map_comp, hl]
  have h₂ : (pSpace p).map (sheet F p I true) ≫ (pSpace p).map σ =
      (pSpace p).map (sheet F p I false) := by rw [← (pSpace p).map_comp, hr]
  exact Q.interchange (pro_action_pushout p F I) h₁ h₂ (pMap p (embed p F left))
    (pMap p (embed p F right)) u hu hv (pro_double_ext p F) (pro_overlap_agreement p F I hI)

end

end ScottishSixteen.Support.Perf
end
