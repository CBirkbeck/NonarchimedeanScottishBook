module

public import LocalPerfectoid.Questions.Q30.SeriesPrincipal
public import LocalPerfectoid.Questions.Q30.Endpoints
public import LocalPerfectoid.Questions.Q30.Reduction

/-!
# Strong noetherianity of the constrained Laurent annulus

Induct on the number of Tate variables, keeping the interval arbitrary with
rational endpoints except that the limiting endpoint is also allowed. In
the inductive step, work modulo a single series with nonzero empty component.
Apply Weierstrass reduction near irrational points and ordinary strong
noetherianity on rational pieces. The bounded endpoint shifts permit
patching at any rational cut, even when the series is a nonunit there.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Radii Patching.Restricted TauCeti TauCeti.Huber

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]
    {L T : ℝ}

include p in
theorem piece_series_noetherian (n : ℕ) (ha : a ≤ L) (h : L < T) (hb : T ≤ b)
    (hL : ¬Irrational L) (hT : ¬Irrational T ∨ T = b) :
    IsNoetherianRing (Series n ↥(piece F h.le (h.trans_le hb))) := by
  induction n generalizing L T with
  | zero =>
    have := piece_noetherian (F := F) p ha h hb hL hT
    exact noetherian_zero
  | succ n ih =>
    apply Interval.series_noetherian_of_principal
    intro g hg
    let P {l r : ℝ} (hl : L ≤ l) (hlr : l < r) (hr : r ≤ T) :=
      IsNoetherianRing (Series (n + 1) ↥(piece F hlr.le (hlr.trans_le (hr.trans hb))) ⧸
        Ideal.span {seriesRes F (n + 1) hl hlr.le hr (hlr.trans_le (hr.trans hb)) g})
    suffices P le_rfl h le_rfl by
      unfold P at this
      rwa [seriesRes_self] at this
    apply patch_intervals h hb hL hT @P Set.finite_empty
    · intro l r hl hlr hr il ir hs
      have := series_noetherian_ordinary (F := F) p (n + 1) (ha.trans hl) hlr.le
        (hr.trans hb) (hlr.trans_le (hr.trans hb)) il ir hs
      unfold P
      infer_instance
    · intro t ht ht' hi
      obtain ⟨d, e, ht'', hs⟩ := near_irrational p g hg ht ht' hi
      refine ⟨d, e, ht'', ?_⟩
      intro l r hl hlr hr il ir hsub
      exact hs hl hlr.le hr (hlr.trans_le (hr.trans hb)) hsub
        (ih (ha.trans hl) hlr (hr.trans hb) il ir)
    · intro l r q hl hu hv hr _ left right
      apply rational_series_noetherian p (n + 1) (ha.trans hl) (hr.trans hb) q hu hv
      · rw [← seriesRes, seriesRes_twice]
        exact left
      · rw [← seriesRes, seriesRes_twice]
        exact right

include p in
theorem strong_piece (ha : a ≤ L) (h : L < T) (hb : T ≤ b)
    (hL : ¬Irrational L) (hT : ¬Irrational T ∨ T = b) :
    IsStronglyNoetherian ↥(piece F h.le (h.trans_le hb)) :=
  strongly_iff_series.mpr fun n ↦ piece_series_noetherian p n ha h hb hL hT

include p in
theorem strongly_noetherian : IsStronglyNoetherian (A F) :=
  strongly_iff_global_series.mpr fun n ↦
    piece_series_noetherian p n le_rfl ((a_lt_s 0).trans (s_lt_b 0))
      le_rfl (fun h ↦ h ⟨1, by simp [a]⟩) (.inr rfl)

open TauCeti.ValuationSpectrum
attribute [local instance] atB

/-- A complete strongly noetherian Tate domain at each prime with a
nonnoetherian stalk of its rational-section presheaf. -/
theorem strong_example (p : ℕ) [Fact p.Prime] :
    let B := A (ZMod p)
    CompleteSpace B ∧ IsTateRing B ∧ IsDomain B ∧ IsStronglyNoetherian B ∧ CharP B p ∧
    ¬IsUniform B ∧ Function.Injective (inputs (ZMod p)).coordinates.ρ ∧
    ∃ x : spa (powerBoundedSubring B), ∀ P : PairOfDefinition B,
      ¬IsNoetherianRing
      ((presentationLimitPresheafInCommRingCat P (powerBoundedSubring B)).stalk x) := by
  obtain ⟨hc, ht, hd, he⟩ := example_at_prime p
  exact ⟨hc, ht, hd, strongly_noetherian p, he⟩

end ScottishThirty.Annulus
end
