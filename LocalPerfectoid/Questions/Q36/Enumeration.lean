module
public import LocalPerfectoid.Questions.Q36.Density
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.SetTheory.Cardinal.Subfield

/-! # Countable algebraic parameters and isometric substitutions -/

@[expose] public section
noncomputable section
namespace ScottishBookTame

variable {K : Type} [NormedField K]

theorem enumerate_algebraic (t : K) :
    ∃ e : ℕ → K, Set.range e = {x : K | IsAlgebraic (Subfield.closure ({t} : Set K)) x} := by
  have : Countable (Subfield.closure ({t} : Set K)) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact (Subfield.cardinalMk_closure_le_max _).trans
      (max_le (Set.countable_singleton _).le_aleph0 le_rfl)
  exact (Algebraic.countable (Subfield.closure ({t} : Set K)) K).exists_eq_range
    ⟨0, isAlgebraic_zero⟩ |>.imp fun _ h ↦ h.symm

theorem algebraic_isometry (p : ℕ) [Fact p.Prime] [CharP K p] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K] (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})
    {x : K} (ha : IsAlgebraic (Subfield.closure ({t} : Set K)) x) (hx : ‖x‖ = ‖t‖) :
    ∃ g : K ≃+* K, Isometry g ∧ g t = x := by
  obtain ⟨f, hf, he⟩ := PowerSubstitution.scaled_substitution (c := (1 : ℝ)) one_pos p t x
    ht ht' ((Real.rpow_one _).trans hx) hd
  have hi : Isometry f := AddMonoidHomClass.isometry_of_norm _
    (fun z ↦ (Real.rpow_one _).symm.trans (hf z))
  have hg := algebraic_good p t ht ht' hd (x := x) ⟨hx.symm ▸ ht, hx.symm ▸ ht'⟩ ha
  have hb := (good_iff_bijective p t ht ht' hd f hi.continuous).mp (he.symm ▸ hg)
  exact ⟨RingEquiv.ofBijective f hb, hi, he⟩

end ScottishBookTame
end
