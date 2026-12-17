module

public import LocalPerfectoid.Questions.Q16.OpenPush
public import LocalPerfectoid.Questions.Q16.SwapAgreement

/-! # The sheaf of the actual twisted adic action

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
    {Y : Sheaf (vTopology p) (Type 1)} (I : Sys)

theorem action_pushout :
    IsPushout ((space p).map (j F p I)) ((space p).map (k F p I))
      ((space p).map (sheet F p I false)) ((space p).map (sheet F p I true)) := by
  refine open_pushout p (OpenGlue.pb _ _) ?_
  intro x
  obtain ⟨i, y, hy⟩ := OpenGlue.cover (j F p I) (k F p I) x
  cases i
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

theorem overlap_iff (u : (space p).obj (chart F p Double) ⟶ Y) :
    (space p).map (j F p I) ≫ u = (space p).map (k F p I) ≫ u ↔ swaps p F I u := by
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
    change (space p).map w ≫ u = (space p).map (w ≫ ProfiniteChart.map F p swap) ≫ u
    rw [← ht, Category.assoc, (space p).map_comp, (space p).map_comp,
      Category.assoc, Category.assoc, h]
    rfl
  · intro h
    refine space_ext p _ _ ?_
    intro X t
    let g : X ⟶ profinite p F Double := show X.space ⟶ chart F p Double from t ≫ j F p I
    have hg (z) : Twisted.coord (coord p F g z) ∈ OpenGlue.locus I := by
      change (j F p I).hom.base (t.hom.base z) ∈ overlap F p I
      rw [j, AdicSpace.ofRestrict_base_apply]
      exact (t.hom.base z).property
    rw [← Category.assoc, ← Category.assoc, ← (space p).map_comp, ← (space p).map_comp,
      k, ← Category.assoc]
    exact h X g hg

theorem overlap_agreement (hI : SupportIdeal I) (u : (space p).obj (chart F p Double) ⟶ Y) :
    (space p).map (j F p I) ≫ u = (space p).map (k F p I) ≫ u ↔
      I ⊆ agreement (c (J := vTopology p) p F) (fromLeft p F u) (fromRight p F u) :=
  (overlap_iff p F I u).trans
    ⟨agreement_of_swaps p F I hI u, swaps_of_agreement p F I hI u⟩

end ScottishSixteen.Support.Perf
end
