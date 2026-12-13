module
public import LocalPerfectoid.Fifteen
public import LocalPerfectoid.TameAbstract
public import LocalPerfectoid.TameModel
public import TauCeti.RingTheory.Valuation.Integers

/-! # Problem 15. A concrete noncoherent Witt ring at every prime -/

@[expose] public section
namespace ScottishFifteen
open scoped NNReal
open Filter Topology Cardinal Set ScottishBookTame.Model
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem countable_values :
    (Set.range (NormedField.valuation (K := K p))).Countable := by
  let F := Subfield.closure ({t p} : Set (K p))
  have : Countable F := mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max ({t p} : Set (K p))).trans (max_le mk_le_aleph0 le_rfl))
  have : Countable (Polynomial F) :=
    Function.Injective.countable (f := fun g : Polynomial F => (g.coeff : ℕ →₀ F))
      AddMonoidAlgebra.coeff_injective
  have hc : {z : K p | IsAlgebraic F z}.Countable := by
    refine (Set.countable_iUnion (fun g : Polynomial F =>
      (g.rootSet_finite (K p)).countable)).mono ?_
    rintro x ⟨g,hg,h⟩
    exact mem_iUnion.mpr ⟨g, Polynomial.mem_rootSet.mpr ⟨hg,h⟩⟩
  refine (hc.image (NormedField.valuation (K := K p))).mono ?_
  rintro _ ⟨z,rfl⟩
  by_cases hz : z = 0
  · subst z
    exact ⟨0,isAlgebraic_zero,rfl⟩
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp (ScottishBookTame.Model.dense p z)
    _ (norm_pos_iff.mpr hz)
  rw [dist_eq_norm, sub_eq_add_neg] at hd
  refine ⟨x,hx,NNReal.eq ?_⟩
  change ‖x‖ = ‖z‖
  symm
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (hd.trans_le (le_max_left _ ‖-x‖))

/-- A perfect nonfield valuation domain in each prime characteristic
whose ring of Witt vectors fails coherence. The example is the valuation
ring of the completed algebraic closure of the Laurent series field. -/
theorem problem15_exists :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O),
      CharP O p ∧ PerfectRing O p ∧ ¬IsField O ∧ ¬TauCeti.IsCoherentRing (WittVector p O) := by
  let v := NormedField.valuation (K := K p)
  let O := v.integer
  have hv : v.Integers O := Valuation.integer.integers v
  have : CharP O p := ((algebraMap O (K p)).charP_iff hv.hom_inj p).mpr inferInstance
  have : PerfectRing (K p) p := IsAlgClosed.perfectRing (K p) p
  have : PerfectRing O p := hv.perfectRing p
  have hf : ¬IsField O := by
    intro h
    let a : O := ⟨t p, (t_lt p).le⟩
    have hne : a ≠ 0 := hv.valuation_pos_iff_ne_zero.mp (t_pos p)
    obtain ⟨b,hb⟩ := h.mul_inv_cancel hne
    exact (show v (algebraMap O (K p) a) < 1 from t_lt p).ne
      (hv.isUnit_iff_valuation_eq_one.mp (isUnit_of_dvd_one ⟨b,hb.symm⟩))
  refine ⟨O,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hf,
    problem15_rank_one p hv hf ?_⟩
  intro hs
  have hc := countable_values p
  rw [Set.range_eq_univ.mpr hs] at hc
  have : Countable ℝ≥0 := Set.countable_univ_iff.mp hc
  obtain ⟨x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ => isClosed_singleton) (Set.iUnion_of_singleton ℝ≥0)
  rw [interior_singleton] at hx
  exact hx.ne_empty rfl

end
end ScottishFifteen
