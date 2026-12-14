module

public import LocalPerfectoid.Shared.MixedInner
public import LocalPerfectoid.Shared.OuterCharts

/-!
# Mixed-characteristic outer charts

Simultaneous block shifting controls the chart map on the entire integral
lattice. This gives the outer analogue of the inner factorisation, and hence
a reduction to the rational charts over the comparison algebras. The final
theorem records this remaining hypothesis explicitly.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.Sparse.Coords

open TauCeti.Huber TauCeti.Perfectoid

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]
    (A : Coords F p)

theorem shift_bounded_block_mixed (M : A.MixedModel) (s t : Bool) (l : List (Term F))
    (hl : ∀ u ∈ l, A.good true u) (hball : ‖(l.map A.value).sum‖ ≤ 1) (i j d : ℚ) :
    ∃ y ∈ A.polynomials, ‖y‖ ≤ 1 ∧ ∃ a b : ℕ,
      ((block i j d l).map A.value).sum * A.P.val 1 ^ a * A.Q.val 1 ^ b =
        y * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ a *
          (A.Q.val 1 * A.Y.val (if t then 1 else -1)) ^ b := by
  obtain ⟨a,b,y,hy,he⟩ := A.simultaneous_shift s t l hl i j d
  refine ⟨y,hy,?_,a,b,?_⟩
  · have h := (A.norm_block_mixed M l (fun v hv => (hl v hv).1) i j d).trans hball
    rw [he, norm_mul, norm_mul, norm_pow, norm_pow, M.norms.X _ (sign_grid p s),
      M.norms.Y _ (sign_grid p t), one_pow, one_pow, mul_one, mul_one] at h
    exact h
  · rw [he,mul_pow,mul_pow]
    ac_rfl

end

variable {p : ℕ} [Fact p.Prime] {F E : Type} [NontriviallyNormedField F]
  {A : Coords F p} (M : A.MixedModel) [CommRing E]

include M in
theorem unitBall_outer_mixed (s t : Bool) (h : A.ring →+* E)
    (hP : IsUnit (h A.elP)) (hQ : IsUnit (h A.elQ))
    (k : A.extended true →+* E)
    (hk : ∀ (x : A.extended true) (a : A.ring), (x : F) = (a : F) → k x = h a)
    (B : Subring E) (hb : ∀ x : A.ring, ‖x‖ ≤ 1 → h x ∈ B)
    (hx : h (A.elX s) * ↑hP.unit⁻¹ ∈ B)
    (hy : h (A.elY t) * ↑hQ.unit⁻¹ ∈ B) (x : A.extended true) (hball : ‖x‖ ≤ 1) :
    k x ∈ B := by
  let T (y : F) : Prop := ∃ hy : y ∈ A.extended true, k ⟨y,hy⟩ ∈ B
  have hz : T 0 := ⟨(A.extended true).zero_mem, by
    change k 0 ∈ B
    rw [map_zero]
    exact B.zero_mem⟩
  have ha : ∀ u v, T u → T v → T (u+v) := by
    rintro u v ⟨hu, hku⟩ ⟨hv, hkv⟩
    refine ⟨(A.extended true).add_mem hu hv, ?_⟩
    change k (⟨u,hu⟩ + ⟨v,hv⟩) ∈ B
    rw [map_add]
    exact B.add_mem hku hkv
  have H : T (x : F) := by
    obtain ⟨l,hl,he⟩ := (show A.expansion true x.val from x.property)
    rw [← he]
    apply A.of_blocks T hz ha l
    intro i j d
    have Hmem : ((block i j d l).map A.value).sum ∈ A.extended true :=
      ⟨block i j d l, fun u hu => hl u (List.mem_filter.mp hu).1, rfl⟩
    refine ⟨Hmem, A.mapped_bound s t h hP hQ k hk B hb hx hy _ ?_⟩
    exact A.shift_bounded_block_mixed M s t l hl (by rw [he]; exact hball) i j d
  obtain ⟨_, h⟩ := H
  exact h

variable [IsUltrametricDist F] [IsTateRing A.ring]

include M in
/-- The outer map agrees with the chart morphism on the sparse subring.
The identity on scalars provides a topologically nilpotent unit on both sides. -/
theorem outer_continuous_mixed [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]
    (s t : Bool) (h : A.ring →+* E) (hc : Continuous h)
    (hP : IsUnit (h A.elP)) (hQ : IsUnit (h A.elQ))
    (hx : IsPowerBounded (h (A.elX s) * ↑hP.unit⁻¹))
    (hy : IsPowerBounded (h (A.elY t) * ↑hQ.unit⁻¹))
    (k : A.extended true →+* E)
    (hk : ∀ (x : A.extended true) (a : A.ring), (x : F) = (a : F) → k x = h a) :
    Continuous k := by
  have := A.uniform M.param
  obtain ⟨B,hB,hb,hx',hy'⟩ := exists_lattice h hc hx hy
  let u : (A.extended true)ˣ :=
    ⟨⟨M.w,A.expansion_scalar true M.mem⟩,
     ⟨M.w⁻¹,A.expansion_scalar true (A.K.inv_mem M.mem)⟩,
     Subtype.ext (mul_inv_cancel₀ M.ne), Subtype.ext (inv_mul_cancel₀ M.ne)⟩
  have hu : IsTopologicallyNilpotent (k u) := by
    rw [hk _ M.unitW rfl]
    exact M.nil_unitW.map hc
  apply continuous_of_bounded_unitBall (A.extended true) k u hu
  apply hB.subset
  rintro _ ⟨x,hx0,rfl⟩
  exact unitBall_outer_mixed M s t h hP hQ k hk B
    (fun a ha => hb a (IsPowerBounded.of_norm_le_one ha)) hx' hy' x hx0

/-- All four outer charts factor via the outer comparison algebra. -/
theorem MixedModel.factor_outer [CompleteSpace F]
    (P : PairOfDefinition A.ring) (s t : Bool) :
    (M.data.outer s t).Factors P (A.extended true).topologicalClosure := by
  let c := M.data.outer s t
  let h := c.ι P
  obtain ⟨hp₀,hq₀,hx₀,hy₀⟩ :=
    M.data.outer_bounds s t h (c.isUnit_ι P) (c.isPowerBounded_fraction P)
  obtain ⟨hp,hx⟩ := M.fraction_unscale h A.elP (A.elX s) hp₀ hx₀
  obtain ⟨hq,hy⟩ := M.fraction_unscale h A.elQ (A.elY t) hq₀ hy₀
  have hpq : IsUnit (h (A.elP * A.elQ)) := by rw [map_mul]; exact hp.mul hq
  obtain ⟨k,hk⟩ := A.outer_lift h hpq
  have hc := outer_continuous_mixed M s t h (c.continuous_ι P) hp hq hx hy k hk
  let f := Subring.inclusion A.le_outer
  have hf : Continuous f := (show Isometry f from Isometry.of_dist_eq fun _ _ => rfl).continuous
  have : IsTateRing A.polynomials.topologicalClosure := inferInstanceAs (IsTateRing A.ring)
  exact RationalChart.factors_of_finite A.polynomials (A.extended true) c P f hf
    k hc (fun x => hk _ _ rfl)


namespace MixedModel

variable [CompleteSpace F]

/-- The two comparison algebras are used on the inner and outer parts of
the cover respectively. -/
def comparisonRing (A : Coords F p) (outer : Bool) : Subring F :=
  (A.extended outer).topologicalClosure

/-- For every choice of pair of definition the canonical map to every
chart factors continuously through its explicit comparison algebra. -/
theorem factors (P : PairOfDefinition A.ring) (i : CoverData.Index) :
    ∃ outer : Bool, (M.data.chart i).Factors P (comparisonRing A outer) := by
  rcases i with s|t|⟨s,t⟩
  · exact ⟨false,M.factor_innerP P s⟩
  · exact ⟨false,M.factor_innerQ P t⟩
  · exact ⟨true,M.factor_outer P s t⟩

/-- Reduction of local perfectoidness to the two comparison rings. The
hypothesis is restricted to rational localisations of those rings. -/
theorem perfectoid_charts_of_comparison
    (h : ∀ outer : Bool, ∀ [IsTateRing (comparisonRing A outer)],
      ∀ Q : PairOfDefinition (comparisonRing A outer),
        ∀ d : RationalChart (comparisonRing A outer), d.Perfectoid Q p)
    (P : PairOfDefinition A.ring) (i : CoverData.Index) : (M.data.chart i).Perfectoid P p := by
  obtain ⟨b,hf⟩ := M.factors P i
  obtain ⟨φ,ψ,hφ,hψ,he⟩ := hf
  have := tate_of_map (comparisonRing A b) φ hφ
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := comparisonRing A b)
  exact ScottishBook.perfectoid_chart_of_factor p _ P Q φ hφ ψ hψ he (h b Q _)

end MixedModel
end LocalPerfectoid.Sparse.Coords
end
