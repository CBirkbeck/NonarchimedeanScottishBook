module

public import LocalPerfectoid.Shared.CompareChar
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away

/-!
# Problem 35. A single rational chart detects nonuniformity

Consider the odd equations `xₘ² = eₘ (w^(2m+1) + u^(2m+1))`, where `u`
is a topologically nilpotent unit and the `eₘ` are idempotents. On the chart
`|w| ≤ |u|` the elements `u^(-m) xₘ` are power-bounded. If that chart is
uniform, one common power of `u` sends every such element into its ring of
definition. We pull this back from the actual completed rational localisation.

The final obstruction uses point evaluations with tangent vectors. This permits
the test at `w = -u` without introducing another completed affinoid algebra.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Obstruction

open TauCeti.Huber TauCeti.Localization LocalPerfectoid.Sparse
open scoped Pointwise

section Algebra

variable {A : Type*} [CommRing A]

/-- The cancellation in the odd-degree equations. -/
theorem scaled_square (u : Aˣ) (w e x : A) (m : ℕ)
    (heq : x ^ 2 = e * (w ^ (m * 2 + 1) + (u : A) ^ (m * 2 + 1))) :
    ((↑u⁻¹ : A) ^ m * x) ^ 2 =
      (u : A) * e * ((w * ↑u⁻¹) ^ (m * 2 + 1) + 1) := by
  have hmul : (u : A) * (w * ↑u⁻¹) = w := by
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have hfactor (d : ℕ) : w ^ d + (u : A) ^ d =
      (u : A) ^ d * ((w * ↑u⁻¹) ^ d + 1) := by
    rw [mul_add, ← mul_pow, hmul, mul_one]
  rw [mul_pow, heq, hfactor, ← pow_mul, pow_succ (u : A)]
  have hone : (↑u⁻¹ : A) ^ (m * 2) * (u : A) ^ (m * 2) = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  calc
    _ = ((↑u⁻¹ : A) ^ (m * 2) * (u : A) ^ (m * 2)) *
        ((u : A) * e * ((w * ↑u⁻¹) ^ (m * 2 + 1) + 1)) := by ac_rfl
    _ = _ := by rw [hone, one_mul]

theorem powerBounded_idempotent [TopologicalSpace A] [IsTopologicalRing A] {e : A}
    (he : IsIdempotentElem e) : IsPowerBounded e := by
  refine isPowerBounded_iff.mpr (((isBounded_singleton (1 : A)).union
    (isBounded_singleton e)).subset ?_)
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact Or.inl (by simp)
  | succ n => exact Or.inr (he.pow_succ_eq n)

end Algebra

section Chart

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- The rational chart with numerator set `{u,w}` and denominator `u`. -/
noncomputable def shrink (u : Bˣ) (w : B) : RationalChart B := by
  classical
  exact ⟨u, {(u : B), w}, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) u.isUnit⟩

omit [IsTateRing B] in
theorem fraction_powerBounded (P : PairOfDefinition B) (u : Bˣ) (w : B) :
    IsPowerBounded ((shrink u w).ι P (w * ↑u⁻¹)) := by
  classical
  let c := shrink u w
  have he : c.ι P (↑u⁻¹ : B) = ↑(c.isUnit_ι P).unit⁻¹ := by
    apply (c.isUnit_ι P).mul_left_cancel
    rw [(c.isUnit_ι P).mul_val_inv, ← map_mul]
    change c.ι P ((u : B) * ↑u⁻¹) = 1
    rw [Units.mul_inv, map_one]
  change IsPowerBounded (c.ι P _)
  rw [map_mul, he]
  exact c.isPowerBounded_fraction P _ (by simp [c, shrink])

omit [IsTateRing B] in
/-- All the scaled coordinates are power-bounded in the completed chart. -/
theorem scaled_powerBounded (P : PairOfDefinition B) (u : Bˣ)
    (hu : IsTopologicallyNilpotent (u : B)) (w e x : B) (m : ℕ)
    (he : IsIdempotentElem e)
    (heq : x ^ 2 = e * (w ^ (m * 2 + 1) + (u : B) ^ (m * 2 + 1))) :
    IsPowerBounded ((shrink u w).ι P ((↑u⁻¹ : B) ^ m * x)) := by
  let c := shrink u w
  apply IsPowerBounded.of_pow (n := 2) (by decide)
  rw [← map_pow, scaled_square u w e x m heq, map_mul, map_mul, map_add, map_one, map_pow]
  exact ((IsPowerBounded.of_isTopologicallyNilpotent (hu.map (c.continuous_ι P))).mul
    (powerBounded_idempotent (he.map (c.ι P)))).mul
      (((fraction_powerBounded P u w).pow _).add isPowerBounded_one)

omit [IsTateRing B] in
/-- Uniformity of the completed chart produces a common bound in the
algebraic subring, before completion, for all base elements whose images
are power-bounded. -/
theorem common_bound (P : PairOfDefinition B) (u : Bˣ)
    (hu : IsTopologicallyNilpotent (u : B)) (w : B)
    (h : IsUniform ((shrink u w).model P)) :
    ∃ N : ℕ, ∀ a : B, IsPowerBounded ((shrink u w).ι P a) →
      ∀ R : Subring B, P.ringOfDefinition ≤ R → w * ↑u⁻¹ ∈ R → (u : B) ^ N * a ∈ R := by
  classical
  let c := shrink u w
  let S := Localization.Away c.den
  let := P.locUniformSpace c.nums c.den S (c.hden P)
  have := P.isUniformAddGroup_locUniformSpace c.nums c.den S (c.hden P)
  have := P.isTopologicalRing_locUniformSpace c.nums c.den S (c.hden P)
  let Q := P.completionLocalization c.nums c.den S (c.hden P)
  obtain ⟨N, hN⟩ := (isUniform_iff.mp h).exists_pow_mul_subset
    (hu.map (c.continuous_ι P)) (Q.isOpen_ringOfDefinition.mem_nhds Q.ringOfDefinition.zero_mem)
  refine ⟨N, fun a ha R hR hw ↦ ?_⟩
  have hmem : c.ι P ((u : B) ^ N * a) ∈ Q.ringOfDefinition := by
    rw [map_mul, map_pow]
    exact hN (Set.mul_mem_mul (Set.mem_singleton _) ha)
  have halg : algebraMap B S ((u : B) ^ N * a) ∈ P.locSubring c.nums c.den S := by
    change P.toCompletionLoc c.nums c.den S (c.hden P) _ ∈
      (P.completionLocalization c.nums c.den S (c.hden P)).ringOfDefinition at hmem
    rw [P.toCompletionLoc_apply, P.completionLocalization_ringOfDefinition,
      PairOfDefinition.coe_mem_completionRingOfDefinition_iff,
      P.localizationUniform_ringOfDefinition] at hmem
    exact hmem
  have hunit : IsUnit ((RingHom.id B) c.den) := u.isUnit
  let f : S →+* B := IsLocalization.Away.lift c.den hunit
  have hf (a : B) : f (algebraMap B S a) = a :=
    IsLocalization.Away.lift_eq c.den hunit a
  have hle : P.locSubring c.nums c.den S ≤ R.comap f := by
    refine (P.locSubring_le_iff _ _ _).mpr ⟨fun b hb ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Subring.mem_comap, hf]
      exact hR hb
    · have he : (divBy t c.den : S) = algebraMap B S (t * ↑u⁻¹) := by
        rw [← divBy_mul_cancel_left (t * ↑u⁻¹) c.den]
        change _ = divBy ((u : B) * (t * ↑u⁻¹)) c.den
        rw [mul_left_comm, Units.mul_inv, mul_one]
      rw [he, Subring.mem_comap, hf]
      simp [c, shrink] at ht
      rcases ht with rfl | rfl
      · rw [Units.mul_inv]
        exact R.one_mem
      · exact hw
  simpa only [Subring.mem_comap, hf] using hle halg

omit [IsTateRing B] in
/-- If each odd equation admits an integral subring test separating
`xₘ/u`, the single completed rational chart is nonuniform. -/
theorem not_uniform_shrink (P : PairOfDefinition B) (u : Bˣ)
    (hu : IsTopologicallyNilpotent (u : B)) (w : B) (e x : ℕ → B)
    (he : ∀ m, IsIdempotentElem (e m))
    (heq : ∀ m, x m ^ 2 = e m * (w ^ (m * 2 + 1) + (u : B) ^ (m * 2 + 1)))
    (htest : ∀ m, ∃ R : Subring B, P.ringOfDefinition ≤ R ∧
      w * ↑u⁻¹ ∈ R ∧ (↑u⁻¹ : B) * x m ∉ R) :
    ¬ IsUniform ((shrink u w).model P) := by
  intro h
  obtain ⟨N, hN⟩ := common_bound P u hu w h
  obtain ⟨R, hR, hw, hx⟩ := htest (N + 1)
  have H := hN _ (scaled_powerBounded P u hu w _ _ _ (he (N + 1)) (heq _)) R hR hw
  apply hx
  rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at H
  exact H

end Chart


section TangentTests

open TrivSqZeroExt

variable {K : Type*} [CommRing K]

/-- Integral dual numbers, requiring integrality in both coordinates. -/
def integralDual (O : Subring K) : Subring (TrivSqZeroExt K K) where
  carrier := {z | z.fst ∈ O ∧ z.snd ∈ O}
  one_mem' := ⟨O.one_mem, O.zero_mem⟩
  zero_mem' := ⟨O.zero_mem, O.zero_mem⟩
  add_mem' ha hb := ⟨O.add_mem ha.1 hb.1, O.add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨O.neg_mem ha.1, O.neg_mem ha.2⟩
  mul_mem' ha hb := ⟨O.mul_mem ha.1 hb.1, O.add_mem
    (O.mul_mem ha.1 hb.2) (O.mul_mem ha.2 hb.1)⟩

/-- The tangent vector `w ↦ -π, x ↦ ε` lies on each odd curve, in every
characteristic. -/
theorem tangent_on_curve (π : K) (m : ℕ) :
    (inr 1 : TrivSqZeroExt K K) ^ 2 =
      (-inl π) ^ (m * 2 + 1) + inl π ^ (m * 2 + 1) := by
  rw [sq, inr_mul_inr, pow_succ, pow_succ, Nat.mul_comm m 2, pow_mul, pow_mul,
    sq (-inl π), neg_mul_neg, ← sq, mul_neg, neg_add_cancel]

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- First-order tests with integral values on power-bounded elements
rule out uniformity of the completed rational localisation. -/
theorem not_uniform_of_tangent_tests (P : PairOfDefinition B) (u : Bˣ)
    (hu : IsTopologicallyNilpotent (u : B)) (w : B) (e x : ℕ → B)
    (he : ∀ m, IsIdempotentElem (e m))
    (heq : ∀ m, x m ^ 2 = e m * (w ^ (m * 2 + 1) + (u : B) ^ (m * 2 + 1)))
    (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (htest : ∀ m, ∃ j : B →+* TrivSqZeroExt K K,
      (∀ b, IsPowerBounded b → j b ∈ integralDual O) ∧
      j u = inl (π : K) ∧ j w = -inl (π : K) ∧ j (x m) = inr 1) :
    ¬ IsUniform ((shrink u w).model P) := by
  apply not_uniform_shrink P u hu w e x he heq
  intro m
  obtain ⟨j, hj, ju, jw, jx⟩ := htest m
  have hi : j (↑u⁻¹ : B) = inl (↑π⁻¹ : K) := by
    apply (u.isUnit.map j).mul_left_cancel
    rw [← map_mul, Units.mul_inv, map_one, ju, ← inl_mul, Units.mul_inv, inl_one]
  refine ⟨(integralDual O).comap j, fun b hb ↦ hj b (mem_powerBoundedSubring.mp (P.le_powerBoundedSubring hb)), ?_, ?_⟩
  · rw [Subring.mem_comap, map_mul, jw, hi, neg_mul, ← inl_mul, Units.mul_inv, inl_one]
    exact (integralDual O).neg_mem (integralDual O).one_mem
  · rw [Subring.mem_comap, map_mul, hi, jx, inl_mul_inr, smul_eq_mul, mul_one]
    exact fun h ↦ hπ h.2

/-- Obstruction for any proposed target. The source carries the equations,
and the target admits lifts of the integral first-order tests. -/
theorem not_stablyUniform_of_tangent_tests {A : Type*} [CommRing A]
    (f : A →+* B) (u : Aˣ) (hu : IsTopologicallyNilpotent (f u))
    (w : A) (e x : ℕ → A) (he : ∀ m, IsIdempotentElem (e m))
    (heq : ∀ m, x m ^ 2 = e m * (w ^ (m * 2 + 1) + (u : A) ^ (m * 2 + 1)))
    (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (htest : ∀ m, ∃ j : B →+* TrivSqZeroExt K K,
      (∀ b, IsPowerBounded b → j b ∈ integralDual O) ∧
      j (f u) = inl (π : K) ∧ j (f w) = -inl (π : K) ∧ j (f (x m)) = inr 1) :
    ¬ IsStablyUniform B := by
  intro h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  let v := Units.map f.toMonoidHom u
  let c := shrink v (f w)
  have hloc : IsUniform (c.model P) :=
    h.isUniform_rationalLocalization P c.nums c.den (by rw [c.span]; exact isOpen_univ)
  refine not_uniform_of_tangent_tests P v hu (f w) (f ∘ e) (f ∘ x)
    (fun m ↦ (he m).map f) ?_ O π hπ htest hloc
  intro m
  simpa only [Function.comp_apply, map_mul, map_pow, map_add, v, Units.coe_map, RingHom.coe_toMonoidHom] using congrArg f (heq m)

end TangentTests


section Curves

open Polynomial TrivSqZeroExt

/-- Coefficient data for the odd curves. The application takes `R = K⟨W⟩`,
`R₀` its unit ball, `w = W` and `u = π`. -/
structure Disc (R : Type*) [CommRing R] where
  R₀ : Subring R
  w : R
  u : Rˣ
  hw : w ∈ R₀
  hu : (u : R) ∈ R₀

namespace Disc

noncomputable section

variable {R : Type*} [CommRing R] (d : Disc R)

/-- The monic equation on the factor indexed by m. -/
def equation (m : ℕ) : R[X] :=
  X ^ 2 - C (d.w ^ (m * 2 + 1) + (d.u : R) ^ (m * 2 + 1))

abbrev Curve (m : ℕ) := AdjoinRoot (d.equation m)
abbrev scalar (m : ℕ) : R →+* d.Curve m := AdjoinRoot.of (d.equation m)
abbrev coord (m : ℕ) : d.Curve m := AdjoinRoot.root (d.equation m)

theorem coord_square (m : ℕ) :
    d.coord m ^ 2 = d.scalar m d.w ^ (m * 2 + 1) +
      d.scalar m d.u ^ (m * 2 + 1) := by
  have h := AdjoinRoot.eval₂_root (d.equation m)
  change eval₂ (d.scalar m) (d.coord m) (X ^ 2 - C _) = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, map_pow, map_pow, sub_eq_zero] at h
  exact h

/-- The integral subring generated by integral coefficients and the
coordinate. This is algebraic subring generation. -/
def integral (m : ℕ) : Subring (d.Curve m) :=
  Subring.closure (insert (d.coord m) (d.scalar m '' (d.R₀ : Set R)))

theorem coord_mem (m : ℕ) : d.coord m ∈ d.integral m :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem scalar_mem (m : ℕ) {a : R} (ha : a ∈ d.R₀) : d.scalar m a ∈ d.integral m :=
  Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha))

variable {K : Type*} [CommRing K]

/-- Specialise the disc at `w = -u` and the coordinate at the square-zero
tangent vector. This is a homomorphism from the actual quadratic quotient. -/
theorem exists_tangent (m : ℕ) (O : Subring K) (ev : R →+* K)
    (hev : ∀ a ∈ d.R₀, ev a ∈ O) (hw : ev d.w = -ev d.u) :
    ∃ j : d.Curve m →+* TrivSqZeroExt K K,
      (∀ a ∈ d.integral m, j a ∈ integralDual O) ∧
      (∀ a, j (d.scalar m a) = inl (ev a)) ∧ j (d.coord m) = inr 1 := by
  let i := (inlHom K K).comp ev
  have hzero : eval₂ i (inr 1) (d.equation m) = 0 := by
    rw [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, map_pow,
      map_pow, sub_eq_zero]
    change (inr 1 : TrivSqZeroExt K K) ^ 2 = inl (ev d.w) ^ _ + inl (ev d.u) ^ _
    rw [hw, inl_neg]
    exact tangent_on_curve (ev d.u) m
  let j := AdjoinRoot.lift i (inr 1) hzero
  have hjs (a) : j (d.scalar m a) = inl (ev a) := AdjoinRoot.lift_of hzero
  have hjx : j (d.coord m) = inr 1 := AdjoinRoot.lift_root hzero
  refine ⟨j, ?_, hjs, hjx⟩
  suffices h : d.integral m ≤ (integralDual O).comap j from fun _ ha ↦ h ha
  apply Subring.closure_le.mpr
  rintro a (rfl | ⟨a, ha, rfl⟩)
  · change j (d.coord m) ∈ integralDual O
    rw [hjx]
    exact ⟨O.zero_mem, O.one_mem⟩
  · change j (d.scalar m a) ∈ integralDual O
    rw [hjs]
    exact ⟨hev _ ha, O.zero_mem⟩

/-- The subring of the product generated by integral sequences and the
diagonal inverse parameter. In the analytic application this is the
bounded product of the curve algebras. -/
def boundedProduct : Subring (∀ m, d.Curve m) :=
  Subring.closure (insert (fun m ↦ d.scalar m (↑d.u⁻¹ : R))
    {a | ∀ m, a m ∈ d.integral m})

theorem bounded_mem {a : ∀ m, d.Curve m} (ha : ∀ m, a m ∈ d.integral m) :
    a ∈ d.boundedProduct :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ha)

def proj (m : ℕ) : d.boundedProduct →+* d.Curve m :=
  (Pi.evalRingHom d.Curve m).comp d.boundedProduct.subtype

def parameter : d.boundedProductˣ where
  val := ⟨fun m ↦ d.scalar m d.u, d.bounded_mem fun m ↦ d.scalar_mem m d.hu⟩
  inv := ⟨fun m ↦ d.scalar m (↑d.u⁻¹ : R), Subring.subset_closure (Set.mem_insert _ _)⟩
  val_inv := by
    apply Subtype.ext
    funext m
    change d.scalar m d.u * d.scalar m (↑d.u⁻¹ : R) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  inv_val := by
    apply Subtype.ext
    funext m
    change d.scalar m (↑d.u⁻¹ : R) * d.scalar m d.u = 1
    rw [← map_mul, Units.inv_mul, map_one]

def variableW : d.boundedProduct :=
  ⟨fun m ↦ d.scalar m d.w, d.bounded_mem fun m ↦ d.scalar_mem m d.hw⟩

def supported (m : ℕ) (a : d.Curve m) (ha : a ∈ d.integral m) : d.boundedProduct :=
  ⟨Pi.single m a, d.bounded_mem fun i ↦ by
    by_cases hi : i = m
    · subst i
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      exact (d.integral i).zero_mem⟩

def component (m : ℕ) := d.supported m 1 (d.integral m).one_mem
def variableX (m : ℕ) := d.supported m (d.coord m) (d.coord_mem m)

theorem component_idempotent (m : ℕ) : IsIdempotentElem (d.component m) := by
  apply Subtype.ext
  funext i
  change Pi.single (M := d.Curve) m 1 i * Pi.single (M := d.Curve) m 1 i =
    Pi.single (M := d.Curve) m 1 i
  by_cases h : i = m
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

theorem odd_equations (m : ℕ) :
    d.variableX m ^ 2 = d.component m * (d.variableW ^ (m * 2 + 1) +
      (d.parameter : d.boundedProduct) ^ (m * 2 + 1)) := by
  apply Subtype.ext
  funext i
  change Pi.single m (d.coord m) i ^ 2 =
    Pi.single (M := d.Curve) m 1 i * (d.scalar i d.w ^ (m * 2 + 1) +
      d.scalar i d.u ^ (m * 2 + 1))
  by_cases h : i = m
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same, one_mul, d.coord_square]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_mul, sq, zero_mul]

/-- **Problem 35, obstruction after lifting the smooth tests.**
Let the coefficients admit an integral evaluation at `w = -π`. A map
from the bounded product to a Tate ring which preserves the defining
parameter and along which all coordinate projections lift integrally
cannot have stably uniform target.

The lifts in this statement are algebraic, apart from their control on
power-bounded elements. In particular the conclusion needs neither
continuity of the lifts nor a choice of norm on the target. -/
theorem not_stablyUniform_of_lifts
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (ev : R →+* K) (hev : ∀ a ∈ d.R₀, ev a ∈ O)
    (hu : ev d.u = π) (hw : ev d.w = -ev d.u)
    (f : d.boundedProduct →+* B)
    (hnil : IsTopologicallyNilpotent (f d.parameter))
    (hlift : ∀ m, ∃ β : B →+* d.Curve m, β.comp f = d.proj m ∧
      ∀ b, IsPowerBounded b → β b ∈ d.integral m) :
    ¬ IsStablyUniform B := by
  apply not_stablyUniform_of_tangent_tests f d.parameter hnil d.variableW d.component
    d.variableX d.component_idempotent d.odd_equations O π hπ
  intro m
  obtain ⟨β, hβ, hi⟩ := hlift m
  obtain ⟨j, hj, hs, hx⟩ := d.exists_tangent m O ev hev hw
  have hbf (a : d.boundedProduct) : β (f a) = (a : ∀ i, d.Curve i) m :=
    RingHom.congr_fun hβ a
  refine ⟨j.comp β, fun b hb ↦ hj _ (hi _ hb), ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, hbf]
    change j (d.scalar m d.u) = _
    rw [hs, hu]
  · rw [RingHom.comp_apply, hbf]
    change j (d.scalar m d.w) = _
    rw [hs, hw, hu, inl_neg]
  · rw [RingHom.comp_apply, hbf]
    change j (Pi.single m (d.coord m) m) = _
    rw [Pi.single_eq_same, hx]

end
end Disc
end Curves


section AdicProducts

/-- Divisibility for a dependent product of rings is coordinatewise. -/
theorem pi_dvd_iff {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    {x y : ∀ i, S i} : x ∣ y ↔ ∀ i, x i ∣ y i := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

private theorem smod_iff {S : Type*} [CommRing S] {x y p : S} {n : ℕ} :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule S S)] ↔ p ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- No finiteness hypothesis on the index set. The ideal in the product
is generated by one element whose components generate the factor ideals. -/
theorem pi_adicComplete {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    (p : ∀ i, S i) (h : ∀ i, IsAdicComplete (Ideal.span {p i}) (S i)) :
    IsAdicComplete (Ideal.span {p}) (∀ i, S i) where
  haus' x hx := by
    funext i
    exact (h i).haus (x i) fun n ↦ smod_iff.mpr (pi_dvd_iff.mp (smod_iff.mp (hx n)) i)
  prec' f hf := by
    have hlim (i : ι) : ∃ L : S i, ∀ n : ℕ, p i ^ n ∣ f n i - L := by
      obtain ⟨L,hL⟩ := (h i).prec (f := fun n ↦ f n i)
        (fun hmn ↦ smod_iff.mpr (pi_dvd_iff.mp (smod_iff.mp (hf hmn)) i))
      exact ⟨L, fun n ↦ smod_iff.mp (hL n)⟩
    choose L hL using hlim
    exact ⟨L, fun n ↦ smod_iff.mpr (pi_dvd_iff.mpr fun i ↦ hL i n)⟩

end AdicProducts

namespace Disc
noncomputable section

variable {R : Type*} [CommRing R] (d : Disc R)

abbrev IntegralProduct := ∀ m, d.integral m

def includeIntegral : d.IntegralProduct →+* d.boundedProduct where
  toFun a := ⟨fun m ↦ (a m : d.Curve m), d.bounded_mem fun m ↦ (a m).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra d.IntegralProduct d.boundedProduct :=
  d.includeIntegral.toAlgebra

def integralParam : d.IntegralProduct := fun m ↦ ⟨d.scalar m d.u, d.scalar_mem m d.hu⟩

theorem integralParam_map :
    algebraMap d.IntegralProduct d.boundedProduct d.integralParam = d.parameter := rfl

theorem integral_injective :
    Function.Injective (algebraMap d.IntegralProduct d.boundedProduct) := by
  intro a b hab
  funext m
  exact Subtype.ext (congrArg (d.proj m) hab)

theorem param_regular : d.integralParam ∈ nonZeroDivisors d.IntegralProduct := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ d.integral_injective ?_
  have h := congrArg (algebraMap d.IntegralProduct d.boundedProduct) hx
  rw [map_mul, map_zero, d.integralParam_map] at h
  apply d.parameter.isUnit.mul_right_cancel
  rw [h, map_zero, zero_mul]

/-- Every element of the generated subring has a denominator bound
simultaneously on all coordinates. -/
theorem exists_common_denominator (a : d.boundedProduct) :
    ∃ n : ℕ, ∀ m, (a.val m) * (d.scalar m d.u) ^ n ∈ d.integral m := by
  obtain ⟨a, ha⟩ := a
  change ∃ n : ℕ, ∀ m, a m * d.scalar m d.u ^ n ∈ d.integral m
  unfold boundedProduct at ha
  induction ha using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · refine ⟨1, fun m ↦ ?_⟩
      rw [pow_one, ← map_mul, Units.inv_mul, map_one]
      exact (d.integral m).one_mem
    · exact ⟨0, fun m ↦ by simpa using (show a m ∈ d.integral m from ha m)⟩
  | zero => exact ⟨0, fun m ↦ by simp⟩
  | one => exact ⟨0, fun m ↦ by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨n+l, fun m ↦ ?_⟩
    rw [Pi.add_apply, add_mul, pow_add, ← mul_assoc, ← mul_assoc]
    apply (d.integral m).add_mem ((d.integral m).mul_mem (hn m)
      ((d.integral m).pow_mem (d.scalar_mem m d.hu) l))
    rw [mul_right_comm]
    exact (d.integral m).mul_mem (hl m) ((d.integral m).pow_mem (d.scalar_mem m d.hu) n)
  | neg a _ ha =>
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, fun m ↦ by rw [Pi.neg_apply, neg_mul]; exact (d.integral m).neg_mem (hn m)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨n+l, fun m ↦ ?_⟩
    rw [Pi.mul_apply, pow_add, mul_mul_mul_comm]
    exact (d.integral m).mul_mem (hn m) (hl m)

instance : IsLocalization.Away d.integralParam d.boundedProduct := by
  apply IsLocalization.Away.mk d.integralParam d.parameter.isUnit
  · intro a
    obtain ⟨n, hn⟩ := d.exists_common_denominator a
    exact ⟨n, fun m ↦ ⟨_, hn m⟩, rfl⟩
  · intro a b h
    exact ⟨0, by rw [d.integral_injective h]⟩

/-- The topology on the source is uniform convergence on all factors. -/
scoped instance (priority := 1100) : UniformSpace d.boundedProduct :=
  awayUniformSpace d.integralParam d.boundedProduct

/-- Use the topology of uniform convergence, distinct from the subspace
topology in the full product of the topological factors. -/
scoped instance (priority := 1100) : TopologicalSpace d.boundedProduct :=
  (awayUniformSpace d.integralParam d.boundedProduct).toTopologicalSpace

scoped instance : IsUniformAddGroup d.boundedProduct :=
  isUniformAddGroup_awayUniformSpace (π := d.integralParam)

scoped instance : IsTopologicalRing d.boundedProduct :=
  isTopologicalRing_awayTopology (π := d.integralParam)

scoped instance : IsTateRing d.boundedProduct :=
  isTateRing_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := d.integralParam))

theorem parameter_topNil : IsTopologicallyNilpotent (d.parameter : d.boundedProduct) :=
  (isPseudoUniformizer_algebraMap_of_hasBasis
    (hasBasis_nhds_zero_awayTopology (π := d.integralParam) (A := d.boundedProduct))).isTopologicallyNilpotent

theorem complete_product (h : ∀ m, IsAdicComplete
    (Ideal.span {d.integralParam m}) (d.integral m)) :
    T2Space d.boundedProduct ∧ CompleteSpace d.boundedProduct := by
  have := pi_adicComplete d.integralParam h
  have hb := hasBasis_nhds_zero_awayTopology (π := d.integralParam) (A := d.boundedProduct)
  exact ⟨t2Space_of_hasBasis hb d.param_regular, completeSpace_of_hasBasis hb d.param_regular⟩

theorem uniform_product (h : ∀ m, ∀ a : d.integral m,
    d.integralParam m ^ 2 ∣ a ^ 2 → d.integralParam m ∣ a) :
    IsUniform d.boundedProduct :=
  isUniform_of_dvd_of_pow_dvd_pow
    (hasBasis_nhds_zero_awayTopology (π := d.integralParam)) (p := 2) (by decide)
    d.param_regular fun a ha ↦ pi_dvd_iff.mpr fun m ↦ h m (a m) (pi_dvd_iff.mp ha m)

private theorem square_dvd {D : Type*} [CommRing D] [TopologicalSpace D]
    [IsTopologicalRing D] [IsTateRing D] {S : Subring D} (hs : S = powerBoundedSubring D)
    {p : S} (hp : IsUnit (p : D)) (a : S) (h : p ^ 2 ∣ a ^ 2) : p ∣ a := by
  subst S
  obtain ⟨b, hb⟩ := h
  have hb' : (a : D) ^ 2 = (p : D) ^ 2 * (b : D) := congrArg (powerBoundedSubring D).subtype hb
  have hx : (↑hp.unit⁻¹ : D) * a ∈ powerBoundedSubring D := by
    rw [mem_powerBoundedSubring]
    apply IsPowerBounded.of_pow (n := 2) (by decide)
    rw [mul_pow, hb', ← mul_assoc, ← mul_pow, hp.val_inv_mul, one_pow, one_mul]
    exact mem_powerBoundedSubring.mp b.property
  exact ⟨⟨_, hx⟩, Subtype.ext (show (a : D) = (p : D) * (↑hp.unit⁻¹ * (a : D)) by
    rw [← mul_assoc, hp.mul_val_inv, one_mul])⟩

private theorem complete_integral {D : Type*} [CommRing D] [UniformSpace D]
    [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
    [IsUniform D] [CompleteSpace D] [T2Space D]
    {S : Subring D} (hs : S = powerBoundedSubring D)
    (p : S) (hp : IsPseudoUniformizer (p : D)) :
    IsAdicComplete (Ideal.span {p}) S := by
  subst S
  exact IsUniform.isAdicComplete_span_singleton p hp

section Analytic

variable [∀ m, UniformSpace (d.Curve m)] [∀ m, IsTopologicalRing (d.Curve m)]
    [∀ m, IsTateRing (d.Curve m)]
    (hI : ∀ m, d.integral m = powerBoundedSubring (d.Curve m))
    (hu : ∀ m, IsTopologicallyNilpotent (d.scalar m d.u))

include hI in
theorem uniform_of_integral :
    IsUniform d.boundedProduct :=
  d.uniform_product fun m ↦ square_dvd (hI m) (d.u.isUnit.map (d.scalar m))

include hI hu in
theorem complete_of_integral [∀ m, IsUniformAddGroup (d.Curve m)]
    [∀ m, IsUniform (d.Curve m)] [∀ m, CompleteSpace (d.Curve m)]
    [∀ m, T2Space (d.Curve m)] :
    T2Space d.boundedProduct ∧ CompleteSpace d.boundedProduct :=
  d.complete_product fun m ↦ complete_integral (hI m) (d.integralParam m)
    (isPseudoUniformizer_iff.mpr ⟨d.u.isUnit.map (d.scalar m), hu m⟩)

include hI hu in
theorem continuous_proj [∀ m, IsUniform (d.Curve m)] (m : ℕ) :
    Continuous (d.proj m) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine (hasBasis_nhds_zero_awayTopology (π := d.integralParam)
    (A := d.boundedProduct)).tendsto_left_iff.mpr ?_
  intro U hU
  obtain ⟨n, hn⟩ :=
    (IsUniform.isBounded_powerBoundedSubring (A := d.Curve m)).exists_pow_mul_subset (hu m) hU
  refine ⟨n, trivial, fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
  have ha : (a m : d.Curve m) ∈ powerBoundedSubring (d.Curve m) := by
    rw [← hI]
    exact (a m).property
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) ha)

include hI in
/-- The analytic form of the obstruction needs only continuous lifts.
Power-boundedness of their values follows automatically. -/
theorem not_stablyUniform_of_continuous_lifts
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    {K : Type*} [CommRing K] (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (ev : R →+* K) (hev : ∀ a ∈ d.R₀, ev a ∈ O)
    (hevπ : ev d.u = π) (hw : ev d.w = -ev d.u)
    (f : d.boundedProduct →+* B) (hf : Continuous f)
    (hlift : ∀ m, ∃ β : B →+* d.Curve m, Continuous β ∧ β.comp f = d.proj m) :
    ¬ IsStablyUniform B := by
  refine d.not_stablyUniform_of_lifts O π hπ ev hev hevπ hw f (d.parameter_topNil.map hf) ?_
  obtain ⟨v, hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  intro m
  obtain ⟨β, hβ, he⟩ := hlift m
  refine ⟨β, he, fun b hb ↦ ?_⟩
  rw [hI, mem_powerBoundedSubring]
  exact hb.map_of_isPseudoUniformizer hv hβ.continuousAt

include hI hu in
/-- In particular the source itself is non-stably-uniform, as witnessed
by its own continuous coordinate projections. -/
theorem not_stablyUniform [∀ m, IsUniform (d.Curve m)]
    {K : Type*} [CommRing K] (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (ev : R →+* K) (hev : ∀ a ∈ d.R₀, ev a ∈ O)
    (hevπ : ev d.u = π) (hw : ev d.w = -ev d.u) :
    ¬ IsStablyUniform d.boundedProduct :=
  d.not_stablyUniform_of_continuous_lifts hI O π hπ ev hev hevπ hw
    (RingHom.id _) continuous_id fun m ↦ ⟨d.proj m, d.continuous_proj hI hu m, rfl⟩

end Analytic
end
end Disc
end LocalPerfectoid.ScottishBook.Obstruction
