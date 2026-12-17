module

public import LocalPerfectoid.Questions.Q30.GraphStalk
public import LocalPerfectoid.Questions.Q30.GaussField
public import LocalPerfectoid.Questions.Q30.ThirtyNext
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# The ambient algebra and multiplication by a principal generator

The graph may have free coordinates on a subinterval. Work in the full
algebra of null families, without using injectivity of the empty component.
Projecting to terms containing a fixed index is a derivation for subset
convolution. Hence every nonempty coefficient of a p-th power vanishes.
The two endpoint norms then give a closed embedding for multiplication.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph

open Filter Topology ZeroAtInftyContinuousMap IsUltrametricDist
open scoped ZeroAtInfty NNReal
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

/-- Null families with subset convolution, before imposing any equations. -/
def Ambient (R : Type) [NormedCommRing R] := Family R

namespace Ambient
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

local instance group : NormedAddCommGroup (Ambient R) :=
  inferInstanceAs (NormedAddCommGroup (Family R))

def family (x : Ambient R) : Family R := x

/-- The coefficient of a square-free monomial. -/
def coeff (x : Ambient R) (s : Finset ℕ) : R := family x s

omit [IsUltrametricDist R] in
@[ext] theorem ext {x y : Ambient R} (h : ∀ s, coeff x s = coeff y s) : x = y :=
  ZeroAtInftyContinuousMap.ext h

instance : One (Ambient R) := ⟨show Family R from
  { toFun := fun s ↦ if s = ∅ then 1 else 0
    continuous_toFun := continuous_of_discreteTopology
    zero_at_infty' := by
      rw [cocompact_eq_cofinite]
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_cofinite_ne (∅ : Finset ℕ)] with s hs
      simp [hs] }⟩

instance : Mul (Ambient R) := ⟨conv⟩

omit [IsUltrametricDist R] in
@[simp] theorem coeff_zero (s : Finset ℕ) : coeff (0 : Ambient R) s = 0 := rfl

omit [IsUltrametricDist R] in
@[simp] theorem coeff_one (s : Finset ℕ) :
    coeff (1 : Ambient R) s = if s = ∅ then 1 else 0 := rfl

omit [IsUltrametricDist R] in
@[simp] theorem coeff_add (x y : Ambient R) (s : Finset ℕ) :
    coeff (x + y) s = coeff x s + coeff y s := rfl

theorem coeff_mul (x y : Ambient R) (s : Finset ℕ) :
    coeff (x * y) s = ∑ t ∈ s.powerset, coeff x t * coeff y (s \ t) := rfl

theorem comm (x y : Ambient R) : x * y = y * x := by
  ext s
  rw [coeff_mul, coeff_mul]
  have hs (t : Finset ℕ) (ht : t ∈ s.powerset) :
      s \ (s \ t) = t := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)
  refine Finset.sum_nbij' (s \ ·) (s \ ·) (fun _ _ ↦ Finset.mem_powerset.mpr
    Finset.sdiff_subset) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset) hs hs ?_
  intro t ht
  rw [hs t ht, mul_comm]

theorem assoc (x y z : Ambient R) : x * y * z = x * (y * z) := by
  ext s
  simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 \ p.2⟩) (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _)⟩
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset),
      Finset.subset_union_left⟩
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp [Finset.union_sdiff_cancel_left (Finset.subset_sdiff.mp h.2).2.symm]
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have he : (s \ v) \ (u \ v) = s \ u := by
      ext a
      simp only [Finset.mem_sdiff]
      have hv : a ∈ v → a ∈ u := fun ha ↦ h.2 ha
      tauto
    simp only [he, mul_assoc]

theorem one_left (x : Ambient R) : 1 * x = x := by
  ext s
  simp [coeff_mul, ite_mul]

theorem distrib (x y z : Ambient R) : x * (y + z) = x * y + x * z := by
  ext s
  simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]

theorem zero_left (x : Ambient R) : 0 * x = 0 := by
  ext s
  simp [coeff_mul]

instance ring : CommRing (Ambient R) where
  __ := (group (R := R)).toAddCommGroup
  mul_assoc := assoc
  mul_comm := comm
  one_mul := one_left
  mul_one x := (comm x 1).trans (one_left x)
  zero_mul := zero_left
  mul_zero x := (comm x 0).trans (zero_left x)
  left_distrib := distrib
  right_distrib x y z := by rw [comm, distrib, comm z x, comm z y]

instance normed : NormedCommRing (Ambient R) where
  __ := group
  __ := ring
  norm_mul_le x y := conv_bound x y

instance [CompleteSpace R] : CompleteSpace (Ambient R) :=
  inferInstanceAs (CompleteSpace (Family R))

theorem coeff_le (x : Ambient R) (s : Finset ℕ) : ‖coeff x s‖ ≤ ‖x‖ := estimate x s

theorem norm_le (x : Ambient R) {C : ℝ} (h : ∀ s, ‖coeff x s‖ ≤ C) : ‖x‖ ≤ C :=
  bound x h

instance : IsUltrametricDist (Ambient R) :=
  isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦
    norm_le _ fun s ↦ (norm_add_le_max _ _).trans (max_le_max (coeff_le x s) (coeff_le y s))

/-- The Euler operator for the i-th square-zero coordinate. -/
def euler (i : ℕ) (x : Ambient R) : Ambient R := show Family R from
  { toFun := fun s ↦ if i ∈ s then coeff x s else 0
    continuous_toFun := continuous_of_discreteTopology
    zero_at_infty' := by
      rw [Metric.tendsto_nhds]
      intro ε he
      filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty (family x)) ε he] with s hs
      split
      · exact hs
      · rwa [dist_self] }

omit [IsUltrametricDist R] in
theorem coeff_euler (i : ℕ) (x : Ambient R) (s : Finset ℕ) :
    coeff (euler i x) s = if i ∈ s then coeff x s else 0 := rfl

theorem euler_mul (i : ℕ) (x y : Ambient R) :
    euler i (x * y) = euler i x * y + x * euler i y := by
  ext s
  rw [coeff_euler, coeff_add, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  by_cases hs : i ∈ s
  · rw [ite_eq_left hs]
    refine Finset.sum_congr rfl ?_
    intro t ht
    by_cases ht' : i ∈ t <;> simp [coeff_euler, Finset.mem_sdiff, hs, ht']
  rw [ite_eq_right hs]
  symm
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht' : i ∉ t := fun h ↦ hs (Finset.mem_powerset.mp ht h)
  simp [coeff_euler, Finset.mem_sdiff, hs, ht']

theorem euler_pow_succ (i : ℕ) (x : Ambient R) (n : ℕ) :
    euler i (x ^ (n + 1)) = (n + 1 : ℕ) • (x ^ n * euler i x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n + 1), euler_mul, ih, smul_mul_assoc,
      mul_right_comm (x ^ n), ← pow_succ, succ_nsmul (x ^ (n + 1) * euler i x) (n + 1)]

theorem coeff_pow_empty (x : Ambient R) (p : ℕ) : coeff (x ^ p) ∅ = coeff x ∅ ^ p := by
  induction p with
  | zero => simp
  | succ n ih => simp [pow_succ, coeff_mul, ih]

theorem coeff_pow (p : ℕ) [Fact p.Prime] [CharP R p] (x : Ambient R) (s : Finset ℕ) :
    coeff (x ^ p) s = if s = ∅ then coeff x ∅ ^ p else 0 := by
  by_cases hs : s = ∅
  · subst s
    rw [ite_eq_left rfl]
    exact coeff_pow_empty x p
  rw [ite_eq_right hs]
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
  let f : Ambient R →+ R := ⟨⟨fun y ↦ coeff y s, rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have h := euler_pow_succ i x n
  change p = n + 1 at hn
  rw [← hn] at h
  have ht : f (euler i (x ^ p)) = 0 := by
    rw [h, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero _ p, zero_mul]
  simpa only [show f (euler i (x ^ p)) = coeff (euler i (x ^ p)) s from rfl,
    coeff_euler, ite_eq_left hi] using ht

theorem coeff_pow_mul (p : ℕ) [Fact p.Prime] [CharP R p] (x y : Ambient R) (s : Finset ℕ) :
    coeff (x ^ p * y) s = coeff x ∅ ^ p * coeff y s := by
  simp [coeff_mul, coeff_pow, ite_mul]

/-- The lower bound uses only the smaller endpoint value of the ordinary
component. The other components of the multiplier need no lower bound. -/
theorem pow_mul_lower (p : ℕ) [Fact p.Prime] [CharP R p] (l r : MulRingNorm R)
    (hn : ∀ x, ‖x‖ = max (l x) (r x)) (g y : Ambient R) :
    min (l (coeff g ∅) ^ p) (r (coeff g ∅) ^ p) * ‖y‖ ≤ ‖g ^ p * y‖ := by
  let c := min (l (coeff g ∅) ^ p) (r (coeff g ∅) ^ p)
  have hc : 0 ≤ c := le_min (pow_nonneg (apply_nonneg _ _) _) (pow_nonneg (apply_nonneg _ _) _)
  by_cases h : c = 0
  · change c * ‖y‖ ≤ _
    rw [h, zero_mul]
    exact norm_nonneg _
  have hp : 0 < c := hc.lt_of_ne (Ne.symm h)
  apply (le_div_iff₀' hp).mp
  apply norm_le
  intro s
  rw [le_div_iff₀' hp]
  refine le_trans ?_ (coeff_le _ s)
  rw [coeff_pow_mul, hn, hn, mul_max_of_nonneg _ _ hc, map_mul, map_mul, map_pow, map_pow]
  exact max_le_max (mul_le_mul_of_nonneg_right (min_le_left _ _) (apply_nonneg _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (apply_nonneg _ _))

/-- Applies to the full algebra and every closed graph subalgebra, also
when some of the coordinates are free. -/
theorem isClosedEmbedding_mul {A : Type} [NormedCommRing A] [CompleteSpace A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (l r : MulRingNorm R)
    (hn : ∀ x, ‖x‖ = max (l x) (r x)) (f : A →+* Ambient R) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (g : A) (hg : coeff (f g) ∅ ≠ 0) : IsClosedEmbedding (fun y : A ↦ g * y) := by
  let c := min (l (coeff (f g) ∅) ^ p) (r (coeff (f g) ∅) ^ p)
  have hc : 0 < c := lt_min (pow_pos (map_pos_of_ne_zero _ hg) _)
    (pow_pos (map_pos_of_ne_zero _ hg) _)
  let K : ℝ≥0 := ⟨‖g ^ (p - 1)‖ / c, div_nonneg (norm_nonneg _) hc.le⟩
  have hK : AntilipschitzWith K (fun y : A ↦ g * y) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    change ‖x - y‖ ≤ ‖g ^ (p - 1)‖ / c * ‖g * (x - y)‖
    rw [div_mul_eq_mul_div, le_div_iff₀' hc]
    have h := pow_mul_lower p l r hn (f g) (f (x - y))
    rw [hf, ← map_pow f, ← map_mul f, hf] at h
    refine h.trans ?_
    have he : g ^ p = g ^ (p - 1) * g := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [he, mul_assoc]
    exact norm_mul_le _ _
  exact hK.isClosedEmbedding (uniformContinuous_addMonoidHom_of_continuous
    (f := AddMonoidHom.mulLeft g) (continuous_const.mul continuous_id))

end Ambient

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {G : Tests R}

/-- Forget the constraints while retaining the convolution multiplication. -/
def ambientMap (G : Tests R) : RingOf G →+* Ambient R where
  toFun := vec
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := by
    apply Ambient.ext
    intro s
    change (if s = ∅ then 1 else if s = {0} then (0 : R) else 0) = _
    simp

theorem atSet_pow (p : ℕ) [Fact p.Prime] [CharP R p] (x : RingOf G) (s : Finset ℕ) :
    atSet s (x ^ p) = if s = ∅ then scalar G x ^ p else 0 := by
  have h := Ambient.coeff_pow p (ambientMap G x) s
  rw [← map_pow] at h
  exact h

/-- The principal multiplication step for the global graph. -/
theorem isClosedEmbedding_mul [CompleteSpace R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (l r : MulRingNorm R) (hn : ∀ x, ‖x‖ = max (l x) (r x))
    (g : RingOf G) (hg : g ≠ 0) : IsClosedEmbedding (fun y : RingOf G ↦ g * y) :=
  Ambient.isClosedEmbedding_mul p l r hn (ambientMap G) (fun _ ↦ rfl) g
    (fun h ↦ hg (scalar_inj (h.trans (map_zero (atSet ∅)).symm)))

/-! ## Graphs on subintervals -/

namespace Interval

/-- On a subinterval the indices in F have no derivative constraint. -/
def ring (G : Tests R) (F : Finset ℕ) : Subring (Ambient R) where
  carrier := {x | ∀ i ∉ F, ∀ s, i ∉ s →
    G.res i (Ambient.coeff x (insert i s)) = G.d i (Ambient.coeff x s)}
  zero_mem' := by intro i _ s _; simp
  one_mem' := by
    intro i _ s _
    by_cases hs : s = ∅ <;> simp [hs, d_one]
  add_mem' := by
    intro x y hx hy i hF s hi
    rw [Ambient.coeff_add, Ambient.coeff_add, map_add, map_add, hx i hF s hi, hy i hF s hi]
  neg_mem' := by
    intro x hx i hF s hi
    change G.res i (-Ambient.coeff x _) = G.d i (-Ambient.coeff x s)
    rw [map_neg, map_neg, hx i hF s hi]
  mul_mem' := by
    intro x y hx hy i hF s hi
    rw [Ambient.coeff_mul, Ambient.coeff_mul, Finset.sum_powerset_insert hi, map_add,
      map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hit : i ∉ t := fun h ↦ hi (Finset.mem_powerset.mp ht h)
    have his : i ∉ s \ t := fun h ↦ hi (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem s hit, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hi, map_mul, map_mul, hy i hF _ his, hx i hF _ hit, G.rule]

variable {F : Finset ℕ}

theorem closed (G : Tests R) (F : Finset ℕ) : IsClosed (ring G F : Set (Ambient R)) := by
  have he (s : Finset ℕ) : Continuous (fun x : Ambient R ↦ Ambient.coeff x s) := by
    let ev : Ambient R →+ R := ⟨⟨fun x ↦ Ambient.coeff x s, rfl⟩, fun _ _ ↦ rfl⟩
    exact AddMonoidHomClass.continuous_of_bound ev 1
      (fun x ↦ by rw [one_mul]; exact Ambient.coeff_le x s)
  change IsClosed {x : Ambient R | ∀ i ∉ F, ∀ s, i ∉ s →
    G.res i (Ambient.coeff x (insert i s)) = G.d i (Ambient.coeff x s)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦
    isClosed_iInter fun _ ↦ isClosed_eq ((G.cont i).comp (he _)) ((G.dc i).comp (he _))

instance [CompleteSpace R] : CompleteSpace ↥(ring G F) :=
  (closed G F).completeSpace_coe

/-- With the free variables set to zero, use the global construction
with the corresponding test derivatives replaced by zero. -/
def mute (G : Tests R) (F : Finset ℕ) : Tests R where
  S := G.S
  res := G.res
  d i := if i ∈ F then 0 else G.d i
  inj := G.inj
  cont := G.cont
  dc i := by
    by_cases h : i ∈ F
    · simp only [ite_eq_left h]
      exact continuous_const
    simpa [h] using G.dc i
  rule i x y := by by_cases h : i ∈ F <;> simp [h, G.rule]

def embed (G : Tests R) (F : Finset ℕ) : RingOf (mute G F) →+* ring G F :=
  (ambientMap (mute G F)).codRestrict _ fun x i hi s hs ↦ by
    have h := test x i s hs
    change G.res i (atSet (insert i s) x) = (if i ∈ F then 0 else G.d i) (atSet s x) at h
    rw [ite_eq_right hi] at h
    exact h

/-- Slice in the free coordinates. The remaining coefficients satisfy
the constrained graph equations, including zero at the discarded indices. -/
def part (x : ring G F) (J : Finset ℕ) (hJ : J ⊆ F) : RingOf (mute G F) := by
  let y : Family R :=
    { toFun := fun s ↦ if Disjoint s F then Ambient.coeff x.val (s ∪ J) else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
        intro ε he
        rw [eventually_cofinite]
        apply ((finite_large x.val.family he).image (fun t ↦ t \ F)).subset
        intro s hs
        by_cases h : Disjoint s F
        · refine ⟨s ∪ J, ?_, ?_⟩
          · simpa only [Set.mem_ofPred_eq, ite_eq_left h, dist_zero_right, Ambient.coeff] using hs
          · dsimp only
            rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hJ,
              Finset.sdiff_eq_self_of_disjoint h, Finset.union_empty]
        · simp [h] at hs
          exact (he.not_ge hs).elim }
  refine ⟨y, ?_⟩
  intro i s hi
  change G.res i (y (insert i s)) = (if i ∈ F then 0 else G.d i) (y s)
  by_cases h : i ∈ F
  · simp [y, h, Finset.disjoint_insert_left]
  have hij : i ∉ J := fun hh ↦ h (hJ hh)
  by_cases hd : Disjoint s F
  · simpa [y, h, hd, Finset.disjoint_insert_left, Finset.insert_union] using
      x.property i h (s ∪ J) (by simp [hi, hij])
  simp [y, h, hd, Finset.disjoint_insert_left]

theorem part_empty (x : ring G F) :
    scalar (mute G F) (part x ∅ (Finset.empty_subset _)) = Ambient.coeff x.val ∅ := by
  change (if Disjoint (∅ : Finset ℕ) F then Ambient.coeff x.val (∅ ∪ ∅) else 0) = _
  simp

theorem coeff_empty_mul (x y : ring G F) :
    Ambient.coeff (x * y).val ∅ = Ambient.coeff x.val ∅ * Ambient.coeff y.val ∅ := by
  change Ambient.coeff (x.val * y.val) ∅ = _
  simp [Ambient.coeff_mul]

/-- Forget all free variables. -/
def retract (G : Tests R) (F : Finset ℕ) : ring G F →+* RingOf (mute G F) where
  toFun x := part x ∅ (Finset.empty_subset _)
  map_one' := by
    apply (show Function.Injective (scalar (mute G F)) from scalar_inj)
    rw [part_empty, map_one]
    change Ambient.coeff 1 ∅ = (1 : R)
    simp
  map_zero' := by
    apply (show Function.Injective (scalar (mute G F)) from scalar_inj)
    rw [part_empty, map_zero]
    rfl
  map_add' x y := by
    apply (show Function.Injective (scalar (mute G F)) from scalar_inj)
    rw [map_add, part_empty, part_empty, part_empty]
    rfl
  map_mul' x y := by
    apply (show Function.Injective (scalar (mute G F)) from scalar_inj)
    rw [map_mul, part_empty, part_empty, part_empty, coeff_empty_mul]

theorem retract_embed (x : RingOf (mute G F)) : retract G F (embed G F x) = x := by
  apply (show Function.Injective (scalar (mute G F)) from scalar_inj)
  exact part_empty _

/-- The square-free monomial on a subset of the free indices. -/
def epsilon (G : Tests R) (F : Finset ℕ) (J : F.powerset) : ring G F := by
  let y : Family R :=
    { toFun := fun s ↦ if s = J.val then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_cofinite_ne J.val] with s hs
        simp [hs] }
  refine ⟨y, ?_⟩
  intro i hi s _
  have h : insert i s ≠ J.val := fun he ↦
    hi (Finset.mem_powerset.mp J.property (he ▸ Finset.mem_insert_self i s))
  change G.res i (if insert i s = J.val then (1 : R) else 0) =
    G.d i (if s = J.val then 1 else 0)
  rw [ite_eq_right h, map_zero]
  split <;> simp [d_one]

theorem epsilon_mul (J : F.powerset) (x : ring G F) (s : Finset ℕ) :
    Ambient.coeff (epsilon G F J * x).val s =
      if J.val ⊆ s then Ambient.coeff x.val (s \ J.val) else 0 := by
  change Ambient.coeff ((epsilon G F J).val * x.val) s = _
  have he (t : Finset ℕ) :
      Ambient.coeff (epsilon G F J).val t = if t = J.val then 1 else 0 := rfl
  simp [Ambient.coeff_mul, he, ite_mul]

/-- Decomposition by the free part of a square-free monomial. -/
theorem expansion (x : ring G F) :
    ∑ J : F.powerset, epsilon G F J * embed G F (part x J (Finset.mem_powerset.mp J.property)) =
      x := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  let ev : ring G F →+ R := ⟨⟨fun z ↦ Ambient.coeff z.val s, rfl⟩, fun _ _ ↦ rfl⟩
  change ev _ = ev x
  rw [map_sum]
  let j : F.powerset := ⟨s ∩ F, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  have ht (J : F.powerset) :
      ev (epsilon G F J * embed G F (part x J (Finset.mem_powerset.mp J.property))) =
        if J.val ⊆ s then
          if Disjoint (s \ J.val) F then Ambient.coeff x.val (s \ J.val ∪ J.val) else 0
        else 0 :=
    epsilon_mul J _ _
  rw [Finset.sum_eq_single j, ht, ite_eq_left (show j.val ⊆ s from Finset.inter_subset_left),
    Finset.sdiff_union_of_subset (show j.val ⊆ s from Finset.inter_subset_left)]
  · have hd : Disjoint (s \ j.val) F := by
      rw [Finset.disjoint_left]
      intro a ha hF
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hF⟩)
    rw [ite_eq_left hd]
    rfl
  · intro J _ hJ
    rw [ht]
    split
    · rename_i h
      apply ite_eq_right
      intro hd
      apply hJ
      apply Subtype.ext
      apply Finset.Subset.antisymm (Finset.subset_inter h (Finset.mem_powerset.mp J.property))
      intro a ha
      obtain ⟨hs, hF⟩ := Finset.mem_inter.mp ha
      by_contra hh
      exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hs, hh⟩) hF
    · rfl
  · simp

/-- The interval ring is finite over the graph with free coordinates
removed, including when the characteristic is two. -/
theorem embed_finite (G : Tests R) (F : Finset ℕ) : (embed G F).Finite := by
  let := (embed G F).toAlgebra
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr ⟨Set.range (epsilon G F), Set.finite_range _, ?_⟩
  apply top_unique
  intro x _
  rw [← expansion x]
  refine Submodule.sum_mem _ fun J _ ↦ ?_
  rw [mul_comm]
  exact Submodule.smul_mem _ (part x J (Finset.mem_powerset.mp J.property))
    (Submodule.subset_span (Set.mem_range_self J))

/-- The principal quotient reduction of §5, applied to the actual graph
with a finite set of free variables. -/
theorem noetherian_of_principal (G : Tests R) (F : Finset ℕ)
    (h : ∀ x : ring G F, Ambient.coeff x.val ∅ ≠ 0 →
      IsNoetherianRing (↥(ring G F) ⧸ Ideal.span {x})) :
    IsNoetherianRing ↥(ring G F) := by
  let := (embed G F).toAlgebra
  have : Module.Finite (RingOf (mute G F)) ↥(ring G F) := embed_finite G F
  let f : ↥(ring G F) →ₐ[RingOf (mute G F)] RingOf (mute G F) :=
    { retract G F with commutes' := retract_embed }
  apply Patching.noetherian_of_retract f
  intro g hg
  exact h (embed G F g) (fun he ↦ hg (scalar_inj (he.trans (map_zero (atSet ∅)).symm)))

theorem isClosedEmbedding_mul [CompleteSpace R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (l r : MulRingNorm R) (hn : ∀ x, ‖x‖ = max (l x) (r x))
    (g : ring G F) (hg : Ambient.coeff g.val ∅ ≠ 0) :
    IsClosedEmbedding (fun y : ring G F ↦ g * y) :=
  Ambient.isClosedEmbedding_mul p l r hn (ring G F).subtype (fun _ ↦ rfl) g hg

/-- The global graph is the special case with no free coordinates. -/
def globalEquiv (G : Tests R) : RingOf G ≃+* ring G ∅ where
  toFun x := ⟨ambientMap G x, fun i _ t ht ↦ test x i t ht⟩
  invFun x := ⟨x.val, fun i t ht ↦ x.property i (Finset.notMem_empty _) t ht⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem pure_unit {a : R} (h : ∀ j, G.d j a = 0) (hu : IsUnit a) :
    IsUnit (pure a h) := by
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  apply isUnit_of_dvd_one
  refine ⟨pure b (horiz_inverse hb h), scalar_inj ?_⟩
  rw [base_mul]
  exact (mul_comm a b |>.trans hb).symm

theorem coeff_pow (p : ℕ) [Fact p.Prime] [CharP R p] (x : ring G F) (s : Finset ℕ) :
    Ambient.coeff (x ^ p).val s = if s = ∅ then Ambient.coeff x.val ∅ ^ p else 0 := by
  have ht := Ambient.coeff_pow p ((ring G F).subtype x) s
  rw [← map_pow] at ht
  exact ht

/-- The Tate unit can have nonzero derivatives at the indices which
are free throughout this interval. -/
theorem tate (G : Tests R) (F : Finset ℕ) {a : R} (hu : IsUnit a)
    (ha : ∀ i ∉ F, G.d i a = 0) (hs : ‖a‖ < 1) :
    TauCeti.Huber.IsTateRing ↥(ring G F) := by
  have h : ∀ i, (mute G F).d i a = 0 := by
    intro i
    change (if i ∈ F then 0 else G.d i) a = (0 : G.S i)
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi]; rfl
    rw [ite_eq_right hi, ha i hi]
  have ht := pure_unit h hu
  apply TauCeti.Huber.IsTateRing.of_isUnit_norm_lt_one (ht.map (embed G F))
  change ‖pure a h‖ < 1
  rwa [pure_norm]

/-- Only principal quotients by elements supported on the empty
coefficient need checking. This is the form used for division near
irrational thresholds, where a nonempty component might have large norm. -/
theorem noetherian_of_scalar [NoZeroDivisors R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (G : Tests R) (F : Finset ℕ)
    (h : ∀ x : ring G F, Ambient.coeff x.val ∅ ≠ 0 →
      (∀ s ≠ ∅, Ambient.coeff x.val s = 0) →
      IsNoetherianRing (↥(ring G F) ⧸ Ideal.span {x})) :
    IsNoetherianRing ↥(ring G F) := by
  apply noetherian_of_principal G F
  intro x hx
  have he := coeff_pow p x
  have hp := h (x ^ p) (by rw [he, ite_eq_left rfl]; exact pow_ne_zero p hx)
    (fun s hs ↦ by rw [he, ite_eq_right hs])
  rw [Patching.noetherian_quotient_iff] at hp ⊢
  exact fun I hi ↦ hp I (I.pow_mem_of_mem hi p (Fact.out : p.Prime).pos)

/-- A unit in the empty component is already a unit on the constrained
graph. Taking the p-th power first puts the inverse in the horizontal
subring, even with free coordinates. -/
theorem isUnit_of_coeff (p : ℕ) [Fact p.Prime] [CharP R p]
    (x : ring G F) (hx : IsUnit (Ambient.coeff x.val ∅)) : IsUnit x := by
  let a := Ambient.coeff x.val ∅ ^ p
  have he := coeff_pow p x
  have ha : ∀ i, (mute G F).d i a = 0 := by
    intro i
    change (if i ∈ F then 0 else G.d i) a = (0 : G.S i)
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi]; rfl
    rw [ite_eq_right hi]
    have ht := (x ^ p).property i hi ∅ (Finset.notMem_empty _)
    rw [he, he, ite_eq_left rfl, ite_eq_right (Finset.insert_nonempty _ _).ne_empty, map_zero] at ht
    exact ht.symm
  have hu := pure_unit ha (hx.pow p)
  have eq : x ^ p = embed G F (pure a ha) := by
    apply Subtype.ext
    apply Ambient.ext
    intro s
    rw [he]
    change _ = (if s = ∅ then a else if s = {0} then 0 else 0)
    simp [a]
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  rw [eq]
  exact hu.map _

end Interval
end ScottishThirty.Graph

namespace ScottishThirty.Annulus

open UniformSpace Graph Topology
open scoped Classical

variable {k : Type} [Field k] {l r s : ℝ}

/-- Changing the radius continuously changes the Gauss norm of a Laurent
polynomial, including at ties between dominant exponents. -/
theorem continuous_poly_radius (x : Poly k l r) : Continuous (fun t ↦ ‖evalPoly t x‖) := by
  let f (i : Exp) (t : ℝ) := if cf x i = 0 then 0 else W t t i
  have hc (i : Exp) : Continuous (f i) := by
    by_cases h : cf x i = 0
    · simp only [f, ite_eq_left h]; exact continuous_const
    simp only [f, ite_eq_right h, W, max_self, wt]
    fun_prop
  exact Continuous.finset_sup'_apply (f := f)
    (Finset.insert_nonempty (0 : Exp) (cf x).support) (fun i _ ↦ hc i)

/-- Multiplicativity at *every* Gauss radius by continuity in the
radius on polynomials, then by density in the completion. -/
theorem norm_product_all (x y : R k s s) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
  have hd : Dense {t : ℝ | Irrational t} :=
    dense_of_exists_between fun _ _ h ↦ exists_irrational_btwn h
  have he : IsClosed {t : ℝ | ‖evalPoly t (a * b)‖ = ‖evalPoly t a‖ * ‖evalPoly t b‖} :=
    isClosed_eq (continuous_poly_radius _) ((continuous_poly_radius _).mul
    (continuous_poly_radius _))
  refine closure_minimal (s := {t : ℝ | Irrational t}) ?_ he (hd s)
  intro t ht
  have h := norm_product ht (↑(evalPoly t a) : R k t t) (↑(evalPoly t b))
  rw [← Completion.coe_mul, ← map_mul, Completion.norm_coe, Completion.norm_coe,
    Completion.norm_coe] at h
  exact h

/-- The ordinary annulus has multiplicative, faithful point norms even
at rational cuts. -/
def gaussNorm (hl : l ≤ s) (hr : s ≤ r) : MulRingNorm (R k l r) where
  toFun x := ‖ev hl hr x‖
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [map_mul, norm_product_all]
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  neg' x := by rw [map_neg, norm_neg]
  eq_zero_of_map_eq_zero' x hx := ev_inj hl hr ((norm_eq_zero.mp hx).trans (map_zero _).symm)

/-- Closed multiplication on the annulus with finitely many free
indices. The characteristic assumption is on the residue field alone. -/
theorem interval_closed_mul (hlr : l ≤ r) (p : ℕ) [Fact p.Prime] [CharP k p]
    {G : Tests (R k l r)} {F : Finset ℕ} (g : Interval.ring G F)
    (hg : Ambient.coeff g.val ∅ ≠ 0) :
    IsClosedEmbedding (fun y : Interval.ring G F ↦ g * y) := by
  have : Nontrivial (R k l r) := NormOneClass.nontrivial
  have : CharP (R k l r) p := charP_of_injective_ringHom (c l r).injective p
  exact Interval.isClosedEmbedding_mul p (gaussNorm le_rfl hlr) (gaussNorm hlr le_rfl)
    (endpoints hlr) g hg

end ScottishThirty.Annulus
end
