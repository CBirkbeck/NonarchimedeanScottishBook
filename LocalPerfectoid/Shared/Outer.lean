module

public import LocalPerfectoid.Shared.CompareChar
public import TauCeti.RingTheory.Huber.Subring
public import TauCeti.RingTheory.Huber.Normed

/-!
# Comparison from dense subrings of finite sums

It suffices to factor the canonical map on a dense ring of finite sums
through a perfect ring of finite sums. The two continuous maps extend to
the corresponding closures. The intermediate closure is perfect because
taking p-th roots is uniformly continuous for the inherited field norm.
The ambient field itself need not be perfect.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber Topology

noncomputable section

/-- A homomorphism inverting t extends across any enlargement of the
source in which each element has a power of t as a common denominator.
There is no requirement that t already be invertible in the enlargement. -/
theorem lift_of_clears_den {R S D : Type*} [CommRing R] [CommRing S] [CommRing D]
    (i : R →+* S) (hi : Function.Injective i) (t : R)
    (hc : ∀ x : S, ∃ (n : ℕ) (a : R), i t ^ n * x = i a)
    (f : R →+* D) (hu : IsUnit (f t)) :
    ∃! g : S →+* D, g.comp i = f := by
  choose N a ha using hc
  let F (x : S) := (↑(hu.unit ^ N x)⁻¹ : D) * f (a x)
  have hF (x : S) : f t ^ N x * F x = f (a x) := by
    exact (hu.unit ^ N x).mul_inv_cancel_left _
  have he (x : S) (n : ℕ) (b : R) (h : i t ^ n * x = i b) : f t ^ n * F x = f b := by
    apply (hu.pow (N x)).mul_left_cancel
    rw [mul_left_comm, hF, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    apply congrArg f
    apply hi
    rw [map_mul, map_pow, map_mul, map_pow, ← h, ← ha x, mul_left_comm]
  have hf (x : R) : F (i x) = f x := by
    simpa only [pow_zero, one_mul] using he (i x) 0 x (by simp)
  let g : S →+* D := {
    toFun := F
    map_one' := by simpa only [map_one] using hf 1
    map_zero' := by simpa only [map_zero] using hf 0
    map_add' := by
      intro x y
      apply (hu.pow (N x + N y)).mul_left_cancel
      rw [he _ _ (t ^ N y * a x + t ^ N x * a y) (by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha x, ← ha y, pow_add,
          mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ x])]
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hF x, ← hF y, pow_add, mul_add,
        mul_assoc, mul_assoc, mul_left_comm _ _ (F x)]
    map_mul' := by
      intro x y
      apply (hu.pow (N x + N y)).mul_left_cancel
      rw [he _ _ (a x * a y) (by
        rw [map_mul, ← ha x, ← ha y, pow_add, mul_mul_mul_comm])]
      rw [map_mul, ← hF x, ← hF y, pow_add, mul_mul_mul_comm] }
  refine ⟨g, RingHom.ext hf, fun h hhi ↦ RingHom.ext fun x ↦ ?_⟩
  apply (hu.pow (N x)).mul_left_cancel
  change f t ^ N x * h x = f t ^ N x * F x
  rw [hF, ← RingHom.congr_fun hhi, ← RingHom.congr_fun hhi, RingHom.comp_apply,
    RingHom.comp_apply, ← map_pow, ← map_mul, ha]

variable {F : Type*} [NontriviallyNormedField F] (r s : Subring F)

/-- The finite sums as elements of their closure. -/
abbrev closureInclusion : r →+* r.topologicalClosure :=
  Subring.inclusion r.le_topologicalClosure

theorem dense_closureInclusion : DenseRange (closureInclusion r) :=
  (denseRange_inclusion_iff (s := (r : Set F)) subset_closure).mpr Set.Subset.rfl

theorem isometry_closureInclusion : Isometry (closureInclusion r) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Continuous ring homomorphisms extend uniquely from finite sums. -/
theorem extend_closure {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [CompleteSpace D] [T2Space D]
    (f : r →+* D) (hf : Continuous f) :
    ∃! g : r.topologicalClosure →+* D,
      Continuous g ∧ ∀ x, g (closureInclusion r x) = f x := by
  have hi := (isometry_closureInclusion r).isUniformInducing
  have hd := dense_closureInclusion r
  have hu := uniformContinuous_of_continuousAt_zero f hf.continuousAt
  refine ⟨IsDenseInducing.extendRingHom hi hd hu,
    ⟨IsDenseInducing.continuous_extendRingHom hi hd hu, IsDenseInducing.extendRingHom_eq hi hd hu⟩,
    fun g hg ↦ ?_⟩
  apply DFunLike.coe_injective
  apply hd.equalizer hg.1 (IsDenseInducing.continuous_extendRingHom hi hd hu)
  exact funext fun x ↦ (hg.2 x).trans (IsDenseInducing.extendRingHom_eq hi hd hu x).symm

/-- Boundedness of the image of the unit ball gives continuity if some
unit maps to a topologically nilpotent element. This applies to the outer
chart even when the target is not known to be uniform. -/
theorem continuous_of_bounded_unitBall {D : Type*} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] (g : s →+* D) (u : sˣ) (hu : IsTopologicallyNilpotent (g u))
    (hb : IsBounded (g '' {x : s | ‖x‖ ≤ 1})) :
    Continuous g := by
  apply continuous_of_continuousAt_zero g
  rw [continuousAt_def, map_zero]
  intro V hV
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hu hV
  have hm : Continuous (fun x : s ↦ (↑(u ^ n)⁻¹ : s) * x) :=
    continuous_const.mul continuous_id
  have hz : Metric.ball (0 : s) 1 ∈ 𝓝 ((↑(u ^ n)⁻¹ : s) * 0) := by
    rw [mul_zero]
    exact Metric.ball_mem_nhds _ one_pos
  refine Filter.mem_of_superset (hm.continuousAt.preimage_mem_nhds hz) ?_
  intro x hx
  have hx' : ‖(↑(u ^ n)⁻¹ : s) * x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  apply hn
  exact Set.mem_mul.mpr ⟨_, rfl, _, ⟨_, hx', rfl⟩, by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, Units.mul_inv_cancel_left]⟩

/-- A single fixed denominator suffices in the unit-ball estimate. -/
theorem continuous_of_scaled_bound {D : Type*} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] (g : s →+* D) (u : sˣ) (hu : IsTopologicallyNilpotent (g u))
    (v : Dˣ) {U : Set D} (hU : IsBounded U)
    (hb : ∀ x : s, ‖x‖ ≤ 1 → (v : D) * g x ∈ U) :
    Continuous g := by
  apply continuous_of_bounded_unitBall s g u hu
  apply ((isBounded_singleton (↑v⁻¹ : D)).mul hU).subset
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_mul.mpr ⟨_, rfl, _, hb x hx, v.inv_mul_cancel_left _⟩

variable [CompleteSpace F]

/-- Taking p-th roots extends to the closure by the identity
‖root(x)‖ ^ p = ‖x‖. -/
theorem perfectRing_closure (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing s p] :
    PerfectRing s.topologicalClosure p := by
  have : CharP s p := (s.subtype.charP_iff s.subtype_injective p).mpr inferInstance
  have : CharP s.topologicalClosure p :=
    (s.topologicalClosure.subtype.charP_iff s.topologicalClosure.subtype_injective p).mpr
      inferInstance
  have : CompleteSpace s.topologicalClosure :=
    s.isClosed_topologicalClosure.completeSpace_coe
  let j := closureInclusion s
  let root : s →+* s := (frobeniusEquiv s p).symm.toRingHom
  have he (x : s) : root x ^ p = x := frobeniusEquiv_symm_pow_p s p x
  have hc : Continuous root := by
    apply continuous_of_continuousAt_zero root
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε ^ p, pow_pos hε _, fun x hx ↦ ?_⟩
    rw [map_zero, dist_zero_right]
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (Fact.out : p.Prime).ne_zero]
    change ‖(↑(root x) : F)‖ ^ p < _
    rw [← norm_pow, ← Subring.coe_pow, he]
    exact (dist_zero_right x).symm.trans_lt hx
  obtain ⟨g, ⟨hg, hge⟩, _⟩ :=
    extend_closure s (j.comp root) ((isometry_closureInclusion s).continuous.comp hc)
  apply PerfectRing.ofSurjective
  intro x
  refine ⟨g x, ?_⟩
  rw [frobenius_def]
  refine (dense_closureInclusion s).induction_on x
    (isClosed_eq (hg.pow p) continuous_id) ?_
  intro y
  rw [hge, RingHom.comp_apply, ← map_pow, he]

variable [IsUltrametricDist F]

omit [CompleteSpace F] in
/-- A continuous homomorphism from a Tate ring supplies the required small
unit in a subring of the ambient field. -/
theorem tate_of_map {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsTateRing R] (f : R →+* s) (hf : Continuous f) : IsTateRing s := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have hu : IsPseudoUniformizer (f a) := ha.map hf
  let u := Units.map s.subtype.toMonoidHom hu.isUnit.unit
  exact s.isTateRing_of_isPseudoUniformizer u
    (hu.map (φ := s.subtype) continuous_subtypeVal)
    (f a).property ((↑hu.isUnit.unit⁻¹ : s).property)

/-- For both the inner and outer charts it suffices to factor on the dense
subring of finite sums, with a continuous map in each direction. The map
from the original finite subring is allowed to have a kernel. -/
theorem RationalChart.perfectoid_of_finite_factor
    (c : RationalChart r.topologicalClosure) (P : PairOfDefinition r.topologicalClosure)
    (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing s p] [IsTateRing r.topologicalClosure]
    (f : r →+* s) (hf : Continuous f)
    (g : s →+* c.model P) (hg : Continuous g)
    (hfg : ∀ x : r, g (f x) = c.ι P (closureInclusion r x)) : c.Perfectoid P p := by
  have hs : CompleteSpace s.topologicalClosure :=
    s.isClosed_topologicalClosure.completeSpace_coe
  have : CharP s.topologicalClosure p :=
    (s.topologicalClosure.subtype.charP_iff s.topologicalClosure.subtype_injective p).mpr
      inferInstance
  have := perfectRing_closure s p
  obtain ⟨φ, ⟨hφ, hφe⟩, _⟩ :=
    extend_closure r ((closureInclusion s).comp f) ((isometry_closureInclusion s).continuous.comp hf)
  have := tate_of_map s.topologicalClosure φ hφ
  obtain ⟨ψ, ⟨hψ, hψe⟩, _⟩ := extend_closure s g hg
  apply c.perfectoid_of_factor P p φ hφ ψ hψ
  apply DFunLike.coe_injective
  apply (dense_closureInclusion r).equalizer (hψ.comp hφ) (c.continuous_ι P)
  exact funext fun x ↦ by
    simp only [Function.comp_apply, RingHom.comp_apply, hφe, hψe, hfg]

end
end LocalPerfectoid.Sparse
