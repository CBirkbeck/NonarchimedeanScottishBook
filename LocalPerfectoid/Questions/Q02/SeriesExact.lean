module

public import LocalPerfectoid.Questions.Q02.GraphExact
public import LocalPerfectoid.Questions.Q02.GraphBound
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map

/-!
# The restricted-series and Laurent steps for a strict difference sequence

The cofinite filter on the multi-indices is used throughout. Thus the
lifting argument works directly with convergent coefficient families
in the restricted subring used in rationalRelationIdeal.
-/

@[expose] public section
noncomputable section

namespace ScottishBook.Question02.Graph
open TauCeti.Huber Filter Topology MvPowerSeries

variable {A B C D : Type*} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]

def extend {φ : A →+* B} (h : Continuous φ) : Restricted A →+* Restricted B :=
  weightedMap h _ _ (fun _ => by simp)

theorem coeff_extend {φ : A →+* B} (h : Continuous φ) (x : Restricted A)
    (i : Fin 1 →₀ ℕ) :
    coeff i (extend h x).val = φ (coeff i x.val) := by
  rw [extend, coe_weightedMap, coeff_map]

theorem extend_relation {φ : A →+* B} (h : Continuous φ) (t s : A) :
    extend h (relation t s) = relation (φ t) (φ s) := by
  rw [relation, map_sub, map_mul, relation, extend, weightedMap_weightedC,
    weightedMap_weightedC, weightedMap_weightedX]

theorem series_ext {x y : Restricted A}
    (h : ∀ i, coeff i x.val = coeff i y.val) : x = y :=
  Subtype.ext (MvPowerSeries.ext h)

private theorem coeff_zero' (i : Fin 1 →₀ ℕ) :
    coeff i (0 : Restricted A).val = (0:A) := map_zero _

private theorem null (x : Restricted A) :
    Tendsto (fun i => coeff i x.val) cofinite (𝓝 0) :=
  isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp x.property)

private def series (x : (Fin 1 →₀ ℕ) → A) (hx : Tendsto x cofinite (𝓝 0)) :
    Restricted A :=
  ⟨x, mem_weightedRestrictedSubring.mpr (isWeightedRestricted_one_weight_iff.mpr hx)⟩

private theorem coeff_series (x : (Fin 1 →₀ ℕ) → A) (hx : Tendsto x cofinite (𝓝 0)) (i) :
    coeff i (series x hx).val = x i := rfl

namespace Square

/-- A strict equaliser with bounded (not necessarily linear) lifts. -/
structure Strict (S : Square A B C D) : Prop where
  cl : Continuous S.l
  cr : Continuous S.r
  cf : Continuous S.f
  cg : Continuous S.g
  inducing : IsInducing (fun a => (S.l a, S.r a))
  exact : S.Exact
  bound : ∃ M : ℝ, ∀ d, ∃ b c, S.f b - S.g c = d ∧ ‖(b,c)‖ ≤ M * ‖d‖

namespace Strict
variable {S : Square A B C D} (H : S.Strict)

def adjoin : Square (Restricted A) (Restricted B) (Restricted C) (Restricted D) where
  l := extend H.cl
  r := extend H.cr
  f := extend H.cf
  g := extend H.cg
  comm a := series_ext fun i => by
    simp only [coeff_extend, S.comm]

/-- Apply the lift separately at each coefficient and use the same bound
to prove both resulting families are restricted. -/
theorem exact_adjoin : H.adjoin.Exact := by
  constructor
  · intro a hl hr
    apply series_ext
    intro i
    rw [coeff_zero']
    apply H.exact.separated
    · rw [← coeff_extend H.cl, show extend H.cl a = 0 from hl, coeff_zero']
    · rw [← coeff_extend H.cr, show extend H.cr a = 0 from hr, coeff_zero']
  · intro b c hbc
    have he (i) : S.f (coeff i b.val) = S.g (coeff i c.val) := by
      rw [← coeff_extend H.cf, ← coeff_extend H.cg, show extend H.cf b = extend H.cg c from hbc]
    choose a hl hr using fun i => H.exact.glue _ _ (he i)
    have ha : Tendsto a cofinite (𝓝 0) := by
      apply H.inducing.tendsto_nhds_iff.mpr
      simp only [Function.comp_def, hl, hr, map_zero]
      exact (null b).prodMk_nhds (null c)
    refine ⟨series a ha, series_ext fun i => ?_, series_ext fun i => ?_⟩
    · rw [adjoin, coeff_extend, coeff_series, hl]
    · rw [adjoin, coeff_extend, coeff_series, hr]
  · intro d
    obtain ⟨M, hM⟩ := H.bound
    choose b c hbc hn using fun i => hM (coeff i d.val)
    have h : Tendsto (fun i => (b i, c i)) cofinite (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
        (fun _ => norm_nonneg _) hn
      simpa only [norm_zero, mul_zero] using (null d).norm.const_mul M
    have hb : Tendsto b cofinite (𝓝 0) := (continuous_fst.tendsto (0 : B × C)).comp h
    have hc : Tendsto c cofinite (𝓝 0) := (continuous_snd.tendsto (0 : B × C)).comp h
    refine ⟨series b hb, series c hc, series_ext fun i => ?_⟩
    rw [AddSubgroupClass.coe_sub, map_sub, adjoin, coeff_extend, coeff_extend,
      coeff_series, coeff_series, hbc]

/-- Exactness on the four actual algebraic graph quotients. The overlap
is the only term requiring a power-multiplicativity hypothesis here. -/
theorem exact_graph (hsq : ∀ a : D, ‖a^2‖ = ‖a‖^2)
    (t s : A) (h : t = 1 ∨ s = 1) :
    (H.adjoin.modOut (relation t s)).Exact := by
  apply H.exact_adjoin.modOut
  change Function.Injective (fun d =>
    extend H.cf (extend H.cl (relation t s)) * d)
  rw [extend_relation, extend_relation]
  apply relation_injective hsq
  rcases h with rfl | rfl <;> simp

theorem closed_ideals [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hC : IsPowMul (norm : C → ℝ)) (hD : IsPowMul (norm : D → ℝ))
    (t s : A) (h : t = 1 ∨ s = 1) :
    IsClosed (Ideal.span {relation t s} : Set (Restricted A)) ∧
    IsClosed (Ideal.span {H.adjoin.l (relation t s)} : Set (Restricted B)) ∧
    IsClosed (Ideal.span {H.adjoin.r (relation t s)} : Set (Restricted C)) ∧
    IsClosed (Ideal.span {H.adjoin.f (H.adjoin.l (relation t s))} : Set (Restricted D)) := by
  simp only [adjoin, extend_relation, ← relation_ideal]
  refine ⟨closed_relation (fun x => hA x (by decide)) _ _ h,
    closed_relation (fun x => hB x (by decide)) _ _ ?_,
    closed_relation (fun x => hC x (by decide)) _ _ ?_,
    closed_relation (fun x => hD x (by decide)) _ _ ?_⟩
  all_goals rcases h with rfl | rfl <;> simp

end Strict
end Square
end ScottishBook.Question02.Graph
end
end
