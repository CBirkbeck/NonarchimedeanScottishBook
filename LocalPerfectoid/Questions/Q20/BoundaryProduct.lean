module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Quotient
public import LocalPerfectoid.Questions.Q20.ShellPow
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Perfectoid.Basic
@[expose] public section

/-! # The sup norm on a product allowing trivial factors -/

noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist
open scoped ENNReal

variable (E : ℕ → Type) [∀ i, NormedCommRing (E i)] (h : ∀ i, ‖(1 : E i)‖ ≤ 1)

/-- The bounded product. The bound on the unit allows empty affinoids
among the factors, which could violate `NormOneClass`. -/
def Box (_h : ∀ i, ‖(1 : E i)‖ ≤ 1) : Type := lp E ∞

namespace Box

def subring : Subring (PreLp E) :=
  { lp E ∞ with
    carrier := { f | Memℓp f ∞ }
    one_mem' := ⟨1, by rintro _ ⟨i, rfl⟩; exact h i⟩
    mul_mem' := Memℓp.infty_mul }

instance : NormedCommRing (Box E h) := by
  let rr : Ring (lp E ∞) := inferInstanceAs (Ring (subring E h))
  exact { rr, lp.nonUnitalNormedRing (B := E) with
    mul_comm := fun x y ↦ mul_comm (show lp E ∞ from x) (show lp E ∞ from y) }

instance [∀ i, CompleteSpace (E i)] : CompleteSpace (Box E h) :=
  inferInstanceAs (CompleteSpace (lp E ∞))

variable {E h}

def eval (i : ℕ) : Box E h →+* E i where
  toFun x := (show lp E ∞ from x) i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext] theorem ext {x y : Box E h} (hxy : ∀ i, eval i x = eval i y) : x = y :=
  lp.ext (funext hxy)

def ofFn (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (x : ∀ i, E i) {r : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ r) : Box E h :=
  show lp E ∞ from ⟨x, r, by rintro _ ⟨i, rfl⟩; exact hx i⟩

@[simp] theorem eval_ofFn (x : ∀ i, E i) {r : ℝ} (hx : ∀ i, ‖x i‖ ≤ r) (i) :
    eval i (ofFn h x hx) = x i := rfl

theorem eval_le (x : Box E h) (i : ℕ) : ‖eval i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (show lp E ∞ from x) i

theorem norm_le {x : Box E h} {r : ℝ} (hx : ∀ i, ‖eval i x‖ ≤ r) : ‖x‖ ≤ r :=
  lp.norm_le_of_forall_le' (f := show lp E ∞ from x) r hx

theorem unit_le : ‖(1 : Box E h)‖ ≤ 1 :=
  norm_le (fun i ↦ by rw [map_one]; exact h i)

theorem eval_continuous (i : ℕ) : Continuous (eval (E := E) (h := h) i) :=
  (LipschitzWith.mk_one fun (x y : Box E h) ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact eval_le _ _).continuous

instance [∀ i, IsUltrametricDist (E i)] : IsUltrametricDist (Box E h) := by
  refine isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ norm_le fun i ↦ ?_
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le_max (eval_le x i) (eval_le y i))

theorem pow_norm (hp : ∀ i (x : E i) (n : ℕ), n ≠ 0 → ‖x ^ n‖ = ‖x‖ ^ n)
    (x : Box E h) (n : ℕ) (hn : n ≠ 0) : ‖x ^ n‖ = ‖x‖ ^ n := by
  have hb : ‖x ^ n‖ ≤ ‖x‖ ^ n := norm_le fun i ↦ by
    rw [map_pow, hp _ _ _ hn]
    exact pow_le_pow_left₀ (norm_nonneg _) (eval_le x i) _
  refine le_antisymm hb ?_
  have hc : ‖x‖ ≤ ‖x ^ n‖ ^ (n : ℝ)⁻¹ := norm_le fun i ↦ by
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
      (show 0 < (n : ℝ) by positivity)).2
    rw [Real.rpow_natCast, ← hp _ _ _ hn, ← map_pow]
    exact eval_le _ _
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
    (show 0 < (n : ℝ) by positivity)).1 at hc
  rwa [Real.rpow_natCast] at hc

end Box
end ScottishTwenty.Shell
end

/-! # The boundary ring of bounded sequences modulo null sequences -/

noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable (E : ℕ → Type) [∀ i, NormedCommRing (E i)] (h : ∀ i, ‖(1 : E i)‖ ≤ 1)

/-- The closed ideal of null sequences. -/
def nullIdeal : Ideal (Box E h) where
  carrier := {x | Tendsto (fun i ↦ ‖Box.eval i x‖) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun i ↦ ‖Box.eval i (0 : Box E h)‖) atTop (𝓝 0)
    simp only [map_zero, norm_zero]; exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ by
      rw [map_add]; exact norm_add_le _ _)
      (show Tendsto (fun i ↦ ‖Box.eval i x‖ + ‖Box.eval i y‖) atTop (𝓝 0) from
        by simpa only [add_zero] using Tendsto.add hx hy)
  smul_mem' := by
    intro x y hy
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ by
      rw [smul_eq_mul, map_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (Box.eval_le _ _) (norm_nonneg _)))
      (show Tendsto (fun i ↦ ‖x‖ * ‖Box.eval i y‖) atTop (𝓝 0) from
        by simpa only [mul_zero] using Tendsto.const_mul ‖x‖ hy)

variable [∀ i, IsUltrametricDist (E i)]

instance null_closed : IsClosed (nullIdeal E h : Set (Box E h)) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.mp hx ε hε
  change Tendsto (fun i ↦ ‖Box.eval i y‖) atTop (𝓝 0) at hy
  rw [dist_eq_norm] at hy'
  filter_upwards [hy.eventually (gt_mem_nhds hε)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have he := (Box.eval_le (x - y) i).trans_lt hy'
  rw [map_sub] at he
  exact lt_of_le_of_lt (by
    simpa only [sub_add_cancel] using
      norm_add_le_max (Box.eval i x - Box.eval i y) (Box.eval i y)) (max_lt he hi)

/-- The boundary ring. -/
abbrev Corona := Box E h ⧸ nullIdeal E h

namespace Corona
instance complete [∀ i, CompleteSpace (E i)] : CompleteSpace (Corona E h) :=
  QuotientAddGroup.completeSpace_left (Box E h) (nullIdeal E h).toAddSubgroup

variable {E h}
abbrev red : Box E h →+* Corona E h := Ideal.Quotient.mk _

omit [∀ i, IsUltrametricDist (E i)] in
theorem red_surj : Function.Surjective (red (E := E) (h := h)) :=
  Ideal.Quotient.mk_surjective

omit [∀ i, IsUltrametricDist (E i)] in
theorem red_eq {x y : Box E h} : red x = red y ↔
    Tendsto (fun i ↦ ‖Box.eval i x - Box.eval i y‖) atTop (𝓝 0) := by
  simp only [red, Ideal.Quotient.eq]
  change Tendsto (fun i ↦ ‖Box.eval i (x - y)‖) _ _ ↔ _
  simp only [map_sub]

omit [∀ i, IsUltrametricDist (E i)] in
theorem red_zero {x : Box E h} : red x = 0 ↔
    Tendsto (fun i ↦ ‖Box.eval i x‖) atTop (𝓝 0) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem norm_le {x : Box E h} {r : ℝ}
    (hx : ∀ᶠ i in atTop, ‖Box.eval i x‖ ≤ r) : ‖red x‖ ≤ r := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp hx
  have hr := (norm_nonneg _).trans (hn n le_rfl)
  let y (i : ℕ) := if n ≤ i then Box.eval i x else 0
  have hy (i) : ‖y i‖ ≤ r := by
    unfold y
    split
    · exact hn _ ‹_›
    · rwa [norm_zero]
  have he : red x = red (Box.ofFn h y hy) := by
    apply red_eq.mpr
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun i hi ↦ ?_⟩)
    simp only [Box.eval_ofFn, y, ite_eq_left hi, sub_self, norm_zero]
  rw [he]
  exact (Ideal.Quotient.norm_mk_le _ _).trans (Box.norm_le hy)

theorem eventually_lt {x : Box E h} {r : ℝ} (hx : ‖red x‖ < r) :
    ∀ᶠ i in atTop, ‖Box.eval i x‖ < r := by
  obtain ⟨y, hy, hy'⟩ := Ideal.Quotient.norm_mk_lt (red x) (sub_pos.mpr hx)
  rw [add_sub_cancel] at hy'
  have hc := red_eq.mp (show red x = red y from hy.symm)
  filter_upwards [hc.eventually (gt_mem_nhds ((norm_nonneg _).trans_lt hx))] with i hi
  exact lt_of_le_of_lt (by
    simpa only [sub_add_cancel] using
      norm_add_le_max (Box.eval i x - Box.eval i y) (Box.eval i y))
    (max_lt hi ((Box.eval_le y i).trans_lt hy'))

theorem norm_le_iff {x : Box E h} {r : ℝ} :
    ‖red x‖ ≤ r ↔ ∀ t, r < t → ∀ᶠ i in atTop, ‖Box.eval i x‖ ≤ t :=
  ⟨fun hx _ ht ↦ (eventually_lt (hx.trans_lt ht)).mono fun _ hi ↦ hi.le,
   fun H ↦ by
    by_contra! h'
    obtain ⟨t, ht, ht'⟩ := exists_between h'
    exact ht'.not_ge (norm_le (H t ht))⟩

instance ultrametric : IsUltrametricDist (Corona E h) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  obtain ⟨a, rfl⟩ := red_surj x
  obtain ⟨b, rfl⟩ := red_surj y
  rw [← map_add]
  apply norm_le_iff.mpr
  intro t ht
  obtain ⟨ha, hb⟩ := max_lt_iff.mp ht
  filter_upwards [eventually_lt ha, eventually_lt hb] with i hi hi'
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le hi.le hi'.le)

theorem unit_le : ‖(1 : Corona E h)‖ ≤ 1 :=
  (show ‖(1 : Corona E h)‖ ≤ ‖(1 : Box E h)‖ from Ideal.Quotient.norm_mk_le _ _).trans Box.unit_le

theorem pow_norm (hp : ∀ i (x : E i) (n : ℕ), n ≠ 0 → ‖x ^ n‖ = ‖x‖ ^ n)
    (x : Corona E h) (n : ℕ) (hn : n ≠ 0) : ‖x ^ n‖ = ‖x‖ ^ n := by
  obtain ⟨a, rfl⟩ := red_surj x
  apply le_antisymm
  · exact norm_pow_le' _ (Nat.pos_of_ne_zero hn)
  rw [← map_pow]
  by_contra! h'
  obtain ⟨t, ht, ht'⟩ := exists_between h'
  apply ht'.not_ge
  rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
    (((norm_nonneg _).trans_lt ht).le) (show 0 < (n : ℝ) by positivity)]
  apply norm_le
  filter_upwards [eventually_lt ht] with i hi
  rw [map_pow, hp _ _ _ hn] at hi
  rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (((norm_nonneg _).trans_lt ht).le)
    (show 0 < (n : ℝ) by positivity), Real.rpow_natCast]
  exact hi.le

end Corona
end ScottishTwenty.Shell
end

/-! # A norm criterion for perfectoidness at an adjustable scale -/

noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {R : Type} [NormedCommRing R] {c : ℝ}

/-- The bound for the inverse is part of the scale. Trivial factors
are allowed, even if c is positive. -/
structure Scale (R : Type) [NormedCommRing R] (c : ℝ) where
  u : Rˣ
  small : ‖(u : R)‖ ≤ c
  large : ‖(↑u⁻¹ : R)‖ ≤ c⁻¹

namespace Scale
variable (w : Scale R c)

def map {S : Type} [NormedCommRing S] (f : R →+* S) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    Scale S c where
  u := Units.map f.toMonoidHom w.u
  small := (hf _).trans w.small
  large := (hf _).trans w.large

include w in
theorem tate [IsUltrametricDist R] (hc : c < 1) : IsTateRing R :=
  IsTateRing.of_isUnit_norm_lt_one w.u.isUnit (w.small.trans_lt hc)

theorem divide {p : ℕ} (hp : 0 < p) (hc : 0 < c)
    {x : R} (hx : ‖x‖ ≤ c ^ p) : ‖(↑w.u⁻¹ : R) ^ p * x‖ ≤ 1 := by
  apply (norm_mul_le _ _).trans
  have hu := (norm_pow_le' (↑w.u⁻¹ : R) hp).trans (pow_le_pow_left₀ (norm_nonneg _) w.large p)
  exact (mul_le_mul hu hx (norm_nonneg _) (by positivity)).trans
    (by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow])

include w in
/-- A power-multiplicative complete ring is perfectoid if it has
approximate p-th roots at precision c^p and p is no larger than that. -/
theorem perfectoid {p : ℕ} [hp : Fact p.Prime] [CompleteSpace R] [IsUltrametricDist R]
    [IsTateRing R] (hc : 0 < c) (hc' : c < 1) (hR : IsPowMul (‖·‖ : R → ℝ))
    (hpr : ‖(p : R)‖ ≤ c ^ p)
    (roots : ∀ x : R, ‖x‖ ≤ 1 → ∃ y : R, ‖y ^ p - x‖ ≤ c ^ p) :
    IsPerfectoidTateRing p R := by
  have hu : IsPseudoUniformizer (w.u : R) :=
    IsPseudoUniformizer.of_norm_lt_one w.u.isUnit (w.small.trans_lt hc')
  have : IsUniform R := IsUniform.of_isPowMul hu hR
  let O := powerBoundedSubring R
  have ball (x : R) : x ∈ O ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hu.isPowerBounded_iff_norm_le_one hR)
  let t : O := ⟨w.u, (ball _).mpr (w.small.trans hc'.le)⟩
  have div (x : O) (hx : ‖(x : R)‖ ≤ c ^ p) : t ^ p ∣ x := by
    refine ⟨⟨(↑w.u⁻¹ : R) ^ p * (x : R), (ball _).mpr (w.divide hp.out.pos hc hx)⟩, Subtype.ext ?_⟩
    change (x : R) = (w.u : R) ^ p * ((↑w.u⁻¹ : R) ^ p * (x : R))
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  refine IsPerfectoidTateRing.of_surjective t hu (div (p : O) hpr) fun x ↦ ?_
  obtain ⟨y, hy⟩ := roots _ ((ball _).mp x.property)
  have hy' : ‖y‖ ≤ 1 := approx_integral hp.out (fun z ↦ hR z hp.out.pos)
    ((ball _).mp x.property) (hy.trans (pow_le_one₀ hc.le hc'.le))
  refine ⟨⟨y, (ball _).mpr hy'⟩, div _ ?_⟩
  change ‖x.val - y ^ p‖ ≤ c ^ p
  rwa [norm_sub_rev]

include w in
/-- Scaling one power of the pseudouniformiser removes the possible
failure of the quotient map to lift closed unit balls. -/
theorem quotient_root {p : ℕ} (hp : 0 < p) (hc : 0 < c) (hc' : c < 1)
    (roots : ∀ x : R, ‖x‖ ≤ 1 → ∃ y : R, ‖y ^ p - x‖ ≤ c ^ p * c ^ p)
    (I : Ideal R) (x : R ⧸ I) (hx : ‖x‖ ≤ 1) :
    ∃ y : R ⧸ I, ‖y ^ p - x‖ ≤ c ^ p := by
  have hc0 := pow_pos hc p
  have hbound : ‖x‖ < (c ^ p)⁻¹ :=
    hx.trans_lt ((one_lt_inv₀ hc0).mpr (pow_lt_one₀ hc.le hc' hp.ne'))
  obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.norm_mk_lt x (sub_pos.mpr hbound)
  rw [add_sub_cancel] at ha
  let m := (w.u : R) ^ p
  let n := (↑w.u⁻¹ : R) ^ p
  have hnm : n * m = 1 := by unfold m n; rw [← mul_pow, Units.inv_mul, one_pow]
  have hm : ‖m‖ ≤ c ^ p :=
    (norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) w.small p)
  have hn : ‖n‖ ≤ (c ^ p)⁻¹ := by
    rw [← inv_pow]
    exact (norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) w.large p)
  have hat : ‖m * a‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul hm ha.le (norm_nonneg _) hc0.le).trans (mul_inv_cancel₀ hc0.ne').le)
  obtain ⟨b, hb⟩ := roots _ hat
  refine ⟨Ideal.Quotient.mk I ((↑w.u⁻¹ : R) * b), ?_⟩
  rw [← map_pow, ← map_sub, mul_pow]
  change ‖Ideal.Quotient.mk I (n * b ^ p - a)‖ ≤ c ^ p
  rw [show n * b ^ p - a = n * (b ^ p - m * a) from by rw [mul_sub, ← mul_assoc n m, hnm, one_mul]]
  exact (Ideal.Quotient.norm_mk_le _ _).trans ((norm_mul_le _ _).trans
    ((mul_le_mul hn hb (norm_nonneg _) (by positivity)).trans
      (by rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul])))

end Scale
end ScottishTwenty.Shell
end

/-! # Perfectoidness of the bounded product and its boundary ring -/

noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {E : ℕ → Type} [∀ i, NormedCommRing (E i)] {c : ℝ}
    (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (w : ∀ i, Scale (E i) c)

def Box.scale : Scale (Box E h) c where
  u := {
    val := Box.ofFn h (fun i ↦ ((w i).u : E i)) (fun i ↦ (w i).small)
    inv := Box.ofFn h (fun i ↦ (↑(w i).u⁻¹ : E i)) (fun i ↦ (w i).large)
    val_inv := by
      apply Box.ext; intro i; rw [map_mul, Box.eval_ofFn, Box.eval_ofFn, map_one, Units.mul_inv]
    inv_val := by
      apply Box.ext; intro i; rw [map_mul, Box.eval_ofFn, Box.eval_ofFn, map_one, Units.inv_mul]
  }
  small := Box.norm_le (fun i ↦ (w i).small)
  large := Box.norm_le (fun i ↦ (w i).large)

variable [∀ i, IsUltrametricDist (E i)]

def Corona.scale : Scale (Corona E h) c :=
  (Box.scale h w).map Corona.red (Ideal.Quotient.norm_mk_le _)

variable
  (hc : 0 < c) (hc' : c < 1)
  (hn : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) {p : ℕ} [hp : Fact p.Prime]

include hn in
omit [∀ i, IsUltrametricDist (E i)] in
theorem Box.pmul : IsPowMul (‖·‖ : Box E h → ℝ) :=
  fun x {_} ha ↦ Box.pow_norm (fun i y _ hb ↦ hn i y (Nat.pos_of_ne_zero hb)) x _ (Nat.ne_of_gt ha)

include hn in
theorem Corona.pmul : IsPowMul (‖·‖ : Corona E h → ℝ) :=
  fun x {_} ha ↦ Corona.pow_norm (fun i y _ hb ↦ hn i y (Nat.pos_of_ne_zero hb)) x _
  (Nat.ne_of_gt ha)

include hn hp in
theorem Box.root {s : ℝ} (hs : s ≤ 1)
    (H : ∀ i (x : E i), ‖x‖ ≤ 1 → ∃ y : E i, ‖y ^ p - x‖ ≤ s)
    (x : Box E h) (hx : ‖x‖ ≤ 1) : ∃ y : Box E h, ‖y ^ p - x‖ ≤ s := by
  choose y hy using fun i ↦ H i _ ((eval_le x i).trans hx)
  have hb (i) : ‖y i‖ ≤ 1 := approx_integral hp.out (fun a ↦ hn i a hp.out.pos)
    ((eval_le x i).trans hx) ((hy i).trans hs)
  refine ⟨ofFn h y hb, norm_le fun i ↦ ?_⟩
  rw [map_sub, map_pow, eval_ofFn]
  exact hy i

variable [∀ i, CompleteSpace (E i)]

include w hc hc' hn hp in
theorem Box.perfectoid [IsTateRing (Box E h)]
    (hpr : ∀ i, ‖(p : E i)‖ ≤ c ^ p)
    (H : ∀ i (x : E i), ‖x‖ ≤ 1 → ∃ y : E i, ‖y ^ p - x‖ ≤ c ^ p) :
    IsPerfectoidTateRing p (Box E h) := by
  apply (scale h w).perfectoid hc hc' (pmul h hn)
  · exact norm_le fun i ↦ by rw [map_natCast]; exact hpr i
  · exact root h hn (pow_le_one₀ hc.le hc'.le) H

include w hc hc' hn hp in
theorem Corona.perfectoid [IsTateRing (Corona E h)]
    (hpr : ∀ i, ‖(p : E i)‖ ≤ c ^ p)
    (H : ∀ i (x : E i), ‖x‖ ≤ 1 → ∃ y : E i, ‖y ^ p - x‖ ≤ c ^ p * c ^ p) :
    IsPerfectoidTateRing p (Corona E h) := by
  apply (scale h w).perfectoid hc hc' (pmul h hn)
  · rw [← map_natCast (red (E := E) (h := h))]
    exact (Ideal.Quotient.norm_mk_le _ _).trans
      (Box.norm_le fun i ↦ by rw [map_natCast]; exact hpr i)
  · have hs := pow_le_one₀ hc.le hc'.le (n := p)
    exact (Box.scale h w).quotient_root hp.out.pos hc hc'
      (Box.root h hn ((mul_le_of_le_one_right (pow_nonneg hc.le p) hs).trans hs) H) _

end ScottishTwenty.Shell
end
