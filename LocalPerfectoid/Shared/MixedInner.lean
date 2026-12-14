module

public import LocalPerfectoid.Shared.MixedCover
public import LocalPerfectoid.Shared.InnerCharts
public import LocalPerfectoid.Shared.PerfectoidRetract

/-!
# Mixed-characteristic inner charts

The degree-zero projection is contractive for a corrected Gauss model.
Positive-degree terms die after the specified completed rational localisation.
Thus each inner chart factors continuously through the degree-zero closure.
The block and projection proofs here specialise the equal-characteristic
arguments to the new model without relying on any exact Frobenius identities.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.Sparse
open TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped Pointwise

/-- A factorisation of the actual canonical map, with both maps continuous. -/
def RationalChart.Factors {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (c : RationalChart R) (P : PairOfDefinition R)
    (S : Type*) [CommRing S] [TopologicalSpace S] : Prop :=
  ∃ (φ : R →+* S) (ψ : S →+* c.model P),
    Continuous φ ∧ Continuous ψ ∧ ψ.comp φ = c.ι P

/-- It suffices that rational localisations of the comparison algebra are
perfectoid. No assumption about the original chart is needed. -/
theorem RationalChart.Factors.perfectoid {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] {c : RationalChart R} {P : PairOfDefinition R}
    {S : Type*} [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsTateRing S]
    (hf : c.Factors P S) (p : ℕ) [Fact p.Prime] (Q : PairOfDefinition S)
    (h : ∀ d : RationalChart S, d.Perfectoid Q p) : c.Perfectoid P p := by
  obtain ⟨φ,ψ,hφ,hψ,he⟩ := hf
  exact ScottishBook.perfectoid_chart_of_factor p c P Q φ hφ ψ hψ he (h _)

theorem RationalChart.factors_of_finite {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] (r s : Subring F)
    (c : RationalChart r.topologicalClosure) (P : PairOfDefinition r.topologicalClosure)
    (f : r →+* s) (hf : Continuous f)
    (g : s →+* c.model P) (hg : Continuous g)
    (hfg : ∀ x : r, g (f x) = c.ι P (closureInclusion r x)) :
    c.Factors P s.topologicalClosure := by
  have hs : CompleteSpace s.topologicalClosure :=
    s.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨φ, ⟨hφ, hφe⟩, _⟩ :=
    extend_closure r ((closureInclusion s).comp f) ((isometry_closureInclusion s).continuous.comp hf)
  obtain ⟨ψ, ⟨hψ, hψe⟩, _⟩ := extend_closure s g hg
  refine ⟨φ,ψ,hφ,hψ,?_⟩
  apply DFunLike.coe_injective
  apply (dense_closureInclusion r).equalizer (hψ.comp hφ) (c.continuous_ι P)
  exact funext fun x ↦ by
    simp only [Function.comp_apply, RingHom.comp_apply, hφe, hψe, hfg]

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]
  {E : Type*} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

section
private theorem vanish_of_factors {R : Type*} [NormedCommRing R] [IsTateRing R]
    (f : R →+* E) (hf : Continuous f) {r u x : R}
    (hr : IsUnit (f r)) (hn : IsTopologicallyNilpotent (f r))
    (hu : IsPowerBounded (f u * ↑hr.unit⁻¹))
    (h : ∀ N : ℕ, ∃ (w : R) (k : ℕ), ‖w‖ = ‖x‖ ∧ x * r^k = r^N * (w * u^k)) :
    f x = 0 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have hb := (isBounded_closedBall_zero (R := R) ‖x‖).image_of_isPseudoUniformizer
    hπ hf.continuousAt
  have hprod := hb.mul (isPowerBounded_iff.mp hu)
  apply (tendsto_const_nhds_iff (l := atTop (α := ℕ))).mp
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V,hV,hVU⟩ := isBounded_iff.mp hprod U hU
  filter_upwards [hn.eventually_mem hV] with N hN
  obtain ⟨w,k,hw,he⟩ := h N
  have eq : f x = f r ^ N * (f w * (f u * ↑hr.unit⁻¹) ^ k) := by
    have hmap := congrArg f he
    simp only [map_mul, map_pow] at hmap
    apply (hr.pow k).mul_right_cancel
    rw [hmap, mul_assoc (f r ^ N), mul_assoc (f w), ← mul_pow, mul_assoc (f u),
      hr.val_inv_mul, mul_one]
  change f x ∈ U
  rw [eq]
  exact hVU (Set.mul_mem_mul hN (Set.mul_mem_mul
    (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hw.le)) (Set.mem_range_self k)))

end

namespace Coords

section
variable (A : Coords F p)

omit [Fact p.Prime] in
theorem norm_block_mixed (M : A.MixedModel) (l : List (Term F)) (hl : ∀ t ∈ l, A.grid t)
    (i j d : ℚ) :
    ‖((block i j d l).map A.value).sum‖ ≤ ‖(l.map A.value).sum‖ := by
  by_cases he : block i j d l = []
  · simp [he]
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ he
  obtain ⟨hm, hs⟩ := List.mem_filter.mp ht
  obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hs
  obtain ⟨_, _, _, hi, hj, hd⟩ := hl t hm
  rw [A.block_value, norm_mul, norm_mul, norm_mul, M.norms.X _ hi, M.norms.Y _ hj,
    M.norms.Z _ hd.inGrid, mul_one, mul_one, mul_one]
  exact M.gauss.projection l hl _ _ _

omit [Fact p.Prime] in
theorem norm_zeroPart_mixed [IsUltrametricDist F] (M : A.MixedModel) (l : List (Term F))
    (hl : ∀ t ∈ l, A.grid t) :
    ‖((zeroPart l).map A.value).sum‖ ≤ ‖(l.map A.value).sum‖ := by
  refine A.of_blocks (fun x => ‖x‖ ≤ ‖(l.map A.value).sum‖) (by simp)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy))
    (zeroPart l) ?_
  intro i j d
  by_cases hd : d = 0
  · have he : block i j d (zeroPart l) = block i j d l := by
      unfold zeroPart block
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : x.d = d
      · simp [hx, hd]
      · simp [hx]
    rw [he]
    exact A.norm_block_mixed M l hl i j d
  · have he : block i j d (zeroPart l) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro x hx
      have h₀ : x.d = 0 := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [h₀, Ne.symm hd]
    simp [he]

end

variable {A : Coords F p} {x u v : F}
section
variable [IsUltrametricDist F]

theorem Projects.bound_mixed (h : A.Projects x u) (M : A.MixedModel) : ‖u‖ ≤ ‖x‖ := by
  obtain ⟨l, hl, rfl, rfl⟩ := h.to_list
  exact A.norm_zeroPart_mixed M l fun t ht => A.allowed_grid (Fact.out : p.Prime).two_le (hl t ht)

theorem Projects.unique_mixed (h : A.Projects x u) (k : A.Projects x v) (M : A.MixedModel) : u = v := by
  have hu := (h.sub k).bound_mixed M
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hu
  exact hu

variable (A) (M : A.MixedModel)

/-- The degree-zero projection on the finite algebra, bundled as a ring map. -/
def retractZeroMixed : A.polynomials →+* A.extended false where
  toFun x := (exists_projection x).choose
  map_zero' := Subtype.ext (Projects.unique_mixed (exists_projection (A := A) 0).choose_spec .zero M)
  map_one' := Subtype.ext (Projects.unique_mixed (exists_projection (A := A) 1).choose_spec
    (projects_self (A.extended false).one_mem) M)
  map_add' x y := Subtype.ext (Projects.unique_mixed (exists_projection (x+y)).choose_spec
    ((exists_projection x).choose_spec.add (exists_projection y).choose_spec) M)
  map_mul' x y := Subtype.ext (Projects.unique_mixed (exists_projection (x*y)).choose_spec
    ((exists_projection x).choose_spec.mul (exists_projection y).choose_spec) M)

theorem retractZeroMixed_spec (x : A.polynomials) :
    A.Projects (x:F) (A.retractZeroMixed M x : F) :=
  (exists_projection x).choose_spec

theorem retractZeroMixed_fix (x : A.extended false) :
    A.retractZeroMixed M (Subring.inclusion A.zero_le x) = x :=
  Subtype.ext ((A.retractZeroMixed_spec M _).unique_mixed (projects_self x.property) M)

theorem continuous_retractZeroMixed : Continuous (A.retractZeroMixed M) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact ((A.retractZeroMixed_spec M x).sub (A.retractZeroMixed_spec M y)).bound_mixed M

end
section
variable (A)
variable [IsUltrametricDist F] (M : A.MixedModel)

include M

/-- Positive degree vanishes on the inner P chart of either sign. -/
theorem vanish_P_mixed (s : Bool) (f : A.ring →+* E) (hf : Continuous f)
    (hu : IsUnit (f A.elP)) (hn : IsTopologicallyNilpotent (f A.elP))
    (hx : IsPowerBounded (f (A.elX s) * ↑hu.unit⁻¹))
    {t : Term F} (ht : A.allowed t) (hd : 0 < t.d)
    (x : A.ring) (he : (x : F) = A.value t) : f x = 0 := by
  let _ := A.tate M.param
  apply vanish_of_factors f hf hu hn hx
  intro N
  obtain ⟨w,k,hw,hc,hwk⟩ := A.factor_P s ht hd N
  refine ⟨⟨_, A.polynomials.le_topologicalClosure (A.finite_term hw)⟩, k, ?_, ?_⟩
  · change ‖A.value w‖ = ‖(x:F)‖
    rw [he, M.norms.norm_value w (A.allowed_grid (Fact.out : p.Prime).two_le hw),
      M.norms.norm_value t (A.allowed_grid (Fact.out : p.Prime).two_le ht), hc]
  · apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, he, coe_elP, coe_elX]
    exact hwk

/-- Positive degree vanishes on the inner Q chart of either sign. -/
theorem vanish_Q_mixed (s : Bool) (f : A.ring →+* E) (hf : Continuous f)
    (hu : IsUnit (f A.elQ)) (hn : IsTopologicallyNilpotent (f A.elQ))
    (hy : IsPowerBounded (f (A.elY s) * ↑hu.unit⁻¹))
    {t : Term F} (ht : A.allowed t) (hd : 0 < t.d)
    (x : A.ring) (he : (x : F) = A.value t) : f x = 0 := by
  let _ := A.tate M.param
  apply vanish_of_factors f hf hu hn hy
  intro N
  obtain ⟨w,k,hw,hc,hwk⟩ := A.factor_Q s ht hd N
  refine ⟨⟨_, A.polynomials.le_topologicalClosure (A.finite_term hw)⟩, k, ?_, ?_⟩
  · change ‖A.value w‖ = ‖(x:F)‖
    rw [he, M.norms.norm_value w (A.allowed_grid (Fact.out : p.Prime).two_le hw),
      M.norms.norm_value t (A.allowed_grid (Fact.out : p.Prime).two_le ht), hc]
  · apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, he, coe_elQ, coe_elY]
    exact hwk

end

namespace MixedModel
variable [IsUltrametricDist F] [CompleteSpace F] (M : A.MixedModel)

omit [T2Space E] [IsTopologicalRing E] in
/-- The unit factors cancel exactly in the sign fractions. -/
theorem fraction_unscale (f : A.ring →+* E) (r x : A.ring)
    (hu : IsUnit (f (r * ↑M.correction⁻¹)))
    (hx : IsPowerBounded (f (x * ↑M.correction⁻¹) * ↑hu.unit⁻¹)) :
    ∃ h : IsUnit (f r), IsPowerBounded (f x * ↑h.unit⁻¹) := by
  have h : IsUnit (f r) := (IsUnit.mul_iff.mp (show IsUnit (f r * f ↑M.correction⁻¹) by rwa [← map_mul])).1
  have h' : f ↑M.correction⁻¹ * ↑hu.unit⁻¹ = ↑h.unit⁻¹ := by
    apply h.mul_left_cancel
    rw [← mul_assoc, ← map_mul]
    exact (Units.mul_inv hu.unit).trans (Units.mul_inv h.unit).symm
  exact ⟨h, by rwa [map_mul, mul_assoc, h'] at hx⟩

omit [T2Space E] in
theorem unscale_nil [IsTateRing A.ring] (f : A.ring →+* E) (hf : Continuous f) (r : A.ring)
    (hn : IsTopologicallyNilpotent (f (r * ↑M.correction⁻¹))) :
    IsTopologicallyNilpotent (f r) := by
  have hu := (IsPowerBounded.of_norm_le_one M.norm_correction.le).map_of_isTateRing hf.continuousAt
  have he := hu.isTopologicallyNilpotent_mul hn
  rwa [← map_mul, mul_left_comm, Units.mul_inv, mul_one] at he

variable [IsTateRing A.ring]
omit [CompleteSpace F] [IsUltrametricDist F] [IsTateRing A.ring] in
private theorem images_of_projects {E : Type*} [CommRing E] (φ : A.ring →+* E)
    (hz : ∀ (t : Term F), A.allowed t → 0 < t.d →
      ∀ x : A.ring, (x : F) = A.value t → φ x = 0)
    {x y : F} (h : A.Projects x y) :
    ∀ a b : A.ring, (a : F) = x → (b : F) = y → φ b = φ a := by
  induction h with
  | zero =>
    intro a b ha hb
    exact congrArg φ (Subtype.ext (hb.trans ha.symm))
  | term t ht =>
    intro a b ha hb
    by_cases hd : t.d = 0
    · rw [ite_eq_left hd] at hb
      exact congrArg φ (Subtype.ext (hb.trans ha.symm))
    · rw [ite_eq_right hd] at hb
      have hp := (A.allowed_grid (Fact.out : p.Prime).two_le ht).2.2.2.2.2.nonnegative
      rw [hz t ht (lt_of_le_of_ne hp (Ne.symm hd)) a ha, show b = 0 from Subtype.ext hb, map_zero]
  | @add x y u v h₁ h₂ ih₁ ih₂ =>
    intro a b ha hb
    let x' : A.ring := ⟨x, A.polynomials.le_topologicalClosure h₁.finite⟩
    let y' : A.ring := ⟨y, A.polynomials.le_topologicalClosure h₂.finite⟩
    let u' : A.ring := ⟨u, A.polynomials.le_topologicalClosure (A.zero_le h₁.target)⟩
    let v' : A.ring := ⟨v, A.polynomials.le_topologicalClosure (A.zero_le h₂.target)⟩
    rw [show a = x' + y' from Subtype.ext ha, show b = u' + v' from Subtype.ext hb,
      map_add, map_add, ih₁ x' u' rfl rfl, ih₂ y' v' rfl rfl]

include M in
private theorem factor_by_retractZeroMixed (P : PairOfDefinition A.ring)
    (c : RationalChart A.ring)
    (hz : ∀ (t : Term F), A.allowed t → 0 < t.d →
      ∀ x : A.ring, (x : F) = A.value t → c.ι P x = 0) : c.Factors P (A.extended false).topologicalClosure := by
  have : IsTateRing A.polynomials.topologicalClosure := inferInstanceAs (IsTateRing A.ring)
  let g := (c.ι P).comp ((closureInclusion A.polynomials).comp (Subring.inclusion A.zero_le))
  have hg : Continuous g := (c.continuous_ι P).comp
    ((isometry_closureInclusion A.polynomials).continuous.comp
      (show Continuous (Subring.inclusion A.zero_le) from continuous_inclusion A.zero_le))
  exact RationalChart.factors_of_finite A.polynomials (A.extended false)
    c P (A.retractZeroMixed M) (A.continuous_retractZeroMixed M) g hg
    (fun x => images_of_projects (c.ι P) hz (A.retractZeroMixed_spec M x)
      (closureInclusion A.polynomials x)
      (closureInclusion A.polynomials (Subring.inclusion A.zero_le (A.retractZeroMixed M x))) rfl rfl)

/-- Both signs of the inner P chart factor via degree zero. -/
theorem factor_innerP (P : PairOfDefinition A.ring) (s : Bool) :
    (M.data.innerP s).Factors P (A.extended false).topologicalClosure := by
  let c := M.data.innerP s
  have hu := c.isUnit_ι P
  obtain ⟨hb, hx⟩ := M.data.innerP_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
  have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
  obtain ⟨hp, hx'⟩ := M.fraction_unscale (c.ι P) A.elP (A.elX s) hu hx
  have hn' := M.unscale_nil (c.ι P) (c.continuous_ι P) A.elP hn
  exact M.factor_by_retractZeroMixed P c
    (fun _ ht hd => A.vanish_P_mixed M s (c.ι P) (c.continuous_ι P) hp hn' hx' ht hd)

/-- Both signs of the inner Q chart factor via degree zero. -/
theorem factor_innerQ (P : PairOfDefinition A.ring) (s : Bool) :
    (M.data.innerQ s).Factors P (A.extended false).topologicalClosure := by
  let c := M.data.innerQ s
  have hu := c.isUnit_ι P
  obtain ⟨hb, hy⟩ := M.data.innerQ_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
  have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
  obtain ⟨hp, hy'⟩ := M.fraction_unscale (c.ι P) A.elQ (A.elY s) hu hy
  have hn' := M.unscale_nil (c.ι P) (c.continuous_ι P) A.elQ hn
  exact M.factor_by_retractZeroMixed P c
    (fun _ ht hd => A.vanish_Q_mixed M s (c.ι P) (c.continuous_ι P) hp hn' hy' ht hd)

end MixedModel
end Coords
end LocalPerfectoid.Sparse
end
