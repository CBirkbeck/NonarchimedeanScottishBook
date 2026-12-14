module

public import LocalPerfectoid.Shared.Sparse
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import TauCeti.RingTheory.Huber.Subring
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Detecting the missing root in the closed span

The ambient data consist of compatible powers of P, Q, X, Y and Z in an
ultrametric field F and the two finite Gauss norm bounds. These bounds are
required on unrestricted coefficients and exponents, independently of the
sparse monoid. We construct the actual closed subring defined by its
admissible exponents, separate the candidate root from it, and apply the
characteristic-p perfectoid criterion in Tau Ceti.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid
noncomputable section

variable {p : ℕ} {F : Type*} [NontriviallyNormedField F]

theorem Degree.inGrid (h : Degree p d) : InGrid p d := by
  obtain ⟨k, n, hn⟩ := h
  exact ⟨k, n, by rw [hn, Int.cast_natCast]⟩

theorem inv_degree (p : ℕ) [Fact p.Prime] : Degree p (p : ℚ)⁻¹ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨1, 1, by simp [hp]⟩

/-- Compatible powers on the p-power grid. Values off the grid are immaterial. -/
structure Powers (F : Type*) [NontriviallyNormedField F] (p : ℕ) where
  val : ℚ → F
  zero : val 0 = 1
  add : ∀ {a b}, InGrid p a → InGrid p b → val (a+b) = val a * val b

theorem Powers.pow (x : Powers F p) (ha : InGrid p a) (n : ℕ) :
    InGrid p (n*a) ∧ x.val (n*a) = x.val a ^ n := by
  induction n with
  | zero =>
    have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
    simp [hz, x.zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, x.add ih.1 ha, ih.2, pow_succ]
    exact ⟨ih.1.add ha, rfl⟩

theorem Powers.root_pow (x : Powers F p) [Fact p.Prime] :
    x.val (p : ℚ)⁻¹ ^ p = x.val 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← (x.pow (inv_degree p).inGrid p).2, mul_inv_cancel₀ hp]

/-- Individual term with its scalar and the exponents of P,Q,X,Y,Z. -/
structure Term (F : Type*) where
  c : F
  m : ℚ
  n : ℚ
  i : ℚ
  j : ℚ
  d : ℚ

structure Coords (F : Type*) [NontriviallyNormedField F] (p : ℕ) where
  K : Subfield F
  P : Powers F p
  Q : Powers F p
  X : Powers F p
  Y : Powers F p
  Z : Powers F p

namespace Coords
variable (A : Coords F p)

/-- The factor that belongs to the coefficient field for the X,Y,Z expansion. -/
def coeff (t : Term F) : F := t.c * A.P.val t.m * A.Q.val t.n

def value (t : Term F) : F := A.coeff t * A.X.val t.i * A.Y.val t.j * A.Z.val t.d

def allowed (t : Term F) : Prop := t.c ∈ A.K ∧ Admissible p t.m t.n t.i t.j t.d

def grid (t : Term F) : Prop :=
  t.c ∈ A.K ∧ InGrid p t.m ∧ InGrid p t.n ∧ InGrid p t.i ∧ InGrid p t.j ∧ Degree p t.d

def finite (x : F) : Prop :=
  ∃ l : List (Term F), (∀ t ∈ l, A.allowed t) ∧ (l.map A.value).sum = x

theorem allowed_grid (hp : 2 ≤ p) {t : Term F} (h : A.allowed t) : A.grid t :=
  ⟨h.1, h.2.1.grid.1, h.2.2.grid.1, h.2.1.grid.2, h.2.2.grid.2, h.2.1.degree hp⟩

theorem finite_term {t : Term F} (h : A.allowed t) : A.finite (A.value t) :=
  ⟨[t], by simpa using h, by simp⟩

theorem finite_zero : A.finite 0 := ⟨[], by simp⟩

theorem finite_scalar {x : F} (hx : x ∈ A.K) : A.finite x := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have h := Mem.cone hz hz (by simp) (by simp)
  have hv := A.finite_term (t := ⟨x, 0, 0, 0, 0, 0⟩) ⟨hx, h, h⟩
  simpa [value, coeff, Powers.zero] using hv

theorem finite_add {x y : F} (hx : A.finite x) (hy : A.finite y) : A.finite (x+y) := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  refine ⟨l ++ s, fun t ht => ?_, by simp⟩
  exact (List.mem_append.mp ht).elim (hl t) (hs t)

theorem finite_induction {C : F → Prop} (hz : C 0) (ha : ∀ x y, C x → C y → C (x+y))
    (ht : ∀ t, A.allowed t → C (A.value t)) {x : F} (hx : A.finite x) : C x := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => simpa using hz
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons]
    exact ha _ _ (ht t (hl _ (by simp))) (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))

private theorem term_mul (hp : 2 ≤ p) (s t : Term F) (hs : A.allowed s) (ht : A.allowed t) :
    A.finite (A.value s * A.value t) := by
  let u : Term F := ⟨s.c*t.c, s.m+t.m, s.n+t.n, s.i+t.i, s.j+t.j, s.d+t.d⟩
  have h := A.finite_term (t := u) ⟨A.K.mul_mem hs.1 ht.1, hs.2.add ht.2⟩
  have hu : A.value u = A.value s * A.value t := by
    dsimp only [value, coeff, u]
    rw [A.P.add hs.2.1.grid.1 ht.2.1.grid.1, A.Q.add hs.2.2.grid.1 ht.2.2.grid.1,
      A.X.add hs.2.1.grid.2 ht.2.1.grid.2, A.Y.add hs.2.2.grid.2 ht.2.2.grid.2,
      A.Z.add (hs.2.1.degree hp).inGrid (ht.2.1.degree hp).inGrid]
    ac_rfl
  rwa [hu] at h

theorem finite_mul (hp : 2 ≤ p) {x y : F} (hx : A.finite x) (hy : A.finite y) :
    A.finite (x * y) := by
  refine A.finite_induction (C := fun a => A.finite (a * y))
    (by rw [zero_mul]; exact A.finite_zero)
    (fun a b ha hb => by rw [add_mul]; exact A.finite_add ha hb) ?_ hx
  intro t ht
  refine A.finite_induction (C := fun b => A.finite (A.value t * b))
    (by rw [mul_zero]; exact A.finite_zero)
    (fun a b ha hb => by rw [mul_add]; exact A.finite_add ha hb) ?_ hy
  exact fun s hs => A.term_mul hp t s ht hs

variable [Fact p.Prime]

/-- The actual finite-sum subring. -/
def polynomials : Subring F where
  carrier := {x | A.finite x}
  zero_mem' := A.finite_zero
  one_mem' := A.finite_scalar A.K.one_mem
  add_mem' := A.finite_add
  mul_mem' := A.finite_mul (Fact.out : p.Prime).two_le
  neg_mem' := fun {x} hx => by
    have h := A.finite_mul (Fact.out : p.Prime).two_le (A.finite_scalar (A.K.neg_mem A.K.one_mem)) hx
    change A.finite (-x)
    simpa using h

/-- The closed span of sparse monomials. -/
def ring : Subring F := A.polynomials.topologicalClosure


/-- Extract a specified block, leaving P and Q in the coefficient field. -/
def block (a b e : ℚ) (l : List (Term F)) : List (Term F) :=
  l.filter fun t => decide (t.i = a ∧ t.j = b ∧ t.d = e)

/-- Evaluation at P = 0, with Q = π. Used only for nonnegative exponents. -/
def atZero (π : Powers F p) (t : Term F) : F :=
  if t.m = 0 then t.c * π.val t.n else 0

/-- Two finite-sum estimates for a Gauss model. Neither estimate involves
sparse admissibility or the closed subring. The first projects to any
coefficient block. The second evaluates a polynomial in nonnegative powers
of P and Q at P = 0. -/
structure Gauss : Prop where
  projection : ∀ (l : List (Term F)), (∀ t ∈ l, A.grid t) → ∀ a b e : ℚ,
    ‖((block a b e l).map A.coeff).sum‖ ≤ ‖(l.map A.value).sum‖
  evaluate : ∃ π : Powers F p, ∀ (l : List (Term F)),
    (∀ t ∈ l, A.grid t ∧ 0 ≤ t.m ∧ 0 ≤ t.n) →
      ‖(l.map (atZero π)).sum‖ ≤ ‖(l.map A.coeff).sum‖

private theorem block_bound {l : List (Term F)} (hl : ∀ t ∈ l, A.allowed t)
    {t : Term F} (ht : t ∈ block 0 0 (p:ℚ)⁻¹ l) :
    A.grid t ∧ 1 ≤ t.m ∧ 1 ≤ t.n := by
  obtain ⟨hm, h⟩ := List.mem_filter.mp ht
  obtain ⟨hi, hj, hd⟩ := of_decide_eq_true h
  have ht' := (hl _ hm).2
  rw [hi, hj, hd] at ht'
  have hp := (Fact.out : p.Prime).two_le
  exact ⟨A.allowed_grid hp (hl _ hm), root_coefficient_bound hp ht'⟩

omit [Fact p.Prime] in
private theorem eval_zero_of_pos (π : Powers F p) (l : List (Term F))
    (hl : ∀ t ∈ l, 1 ≤ t.m) : (l.map (atZero π)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ht : t.m ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hl t (by simp)))
    rw [List.map_cons, List.sum_cons, ih (fun a ha => hl _ (List.mem_cons_of_mem _ ha))]
    simp [atZero, ht]

/-- The candidate root lies a distance at least one from every admissible
finite sum. The two norm comparisons keep all cancellations in P and Q. -/
theorem distance_ge_one (hG : A.Gauss) {x : F} (hx : A.finite x) :
    1 ≤ dist (A.Z.val (p : ℚ)⁻¹) x := by
  obtain ⟨l, hl, rfl⟩ := hx
  let u : Term F := ⟨-1, 0, 0, 0, 0, (p:ℚ)⁻¹⟩
  let s := block 0 0 (p:ℚ)⁻¹ l
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have hu : A.grid u := ⟨A.K.neg_mem A.K.one_mem, hz, hz, hz, hz, inv_degree p⟩
  have hp := hG.projection (u :: l) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hu
    · exact A.allowed_grid (Fact.out : p.Prime).two_le (hl _ ht)) 0 0 (p:ℚ)⁻¹
  have hblock : block 0 0 (p:ℚ)⁻¹ (u :: l) = u :: s := by
    simp [block, u, s]
  rw [hblock] at hp
  obtain ⟨π, hev⟩ := hG.evaluate
  have hs : ∀ t ∈ s, A.grid t ∧ 1 ≤ t.m ∧ 1 ≤ t.n := fun _ ht => A.block_bound hl ht
  have hq := hev (u :: s) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hu, le_rfl, le_rfl⟩
    · obtain ⟨hg, hm, hn⟩ := hs _ ht
      exact ⟨hg, zero_le_one.trans hm, zero_le_one.trans hn⟩)
  have hv := hq.trans hp
  have hsum := eval_zero_of_pos π s fun t ht => (hs _ ht).2.1
  have hvu : A.value u = - A.Z.val (p:ℚ)⁻¹ := by simp [u, value, coeff, Powers.zero]
  have hzu : atZero π u = -1 := by simp [atZero, u, Powers.zero]
  rw [List.map_cons, List.sum_cons, hsum, hzu, add_zero, norm_neg, norm_one,
    List.map_cons, List.sum_cons, hvu, add_comm, ← sub_eq_add_neg,
    ← dist_eq_norm, dist_comm] at hv
  exact hv

theorem root_not_mem (hG : A.Gauss) : A.Z.val (p : ℚ)⁻¹ ∉ A.ring := by
  intro h
  change A.Z.val (p : ℚ)⁻¹ ∈ closure (A.polynomials : Set F) at h
  obtain ⟨x, hx, he⟩ := Metric.mem_closure_iff.mp h 1 zero_lt_one
  exact (A.distance_ge_one hG hx).not_gt he

theorem z_mem : A.Z.val 1 ∈ A.ring := by
  apply A.polynomials.le_topologicalClosure
  change A.finite _
  have hv := A.finite_term (t := ⟨1, 0, 0, 0, 0, 1⟩) ⟨A.K.one_mem, z_admissible p⟩
  simpa [value, coeff, Powers.zero] using hv

theorem no_root [CharP F p] (hG : A.Gauss) :
    ¬ ∃ x : A.ring, (x : F) ^ p = A.Z.val 1 := by
  rintro ⟨x, hx⟩
  have he : A.Z.val (p:ℚ)⁻¹ = (x:F) := by
    apply frobenius_inj F p
    rw [frobenius_def, frobenius_def, hx, A.Z.root_pow]
  exact A.root_not_mem hG (he.symm ▸ x.property)

/-- A scalar subfield with a nonzero topologically nilpotent element. -/
def hasParameter : Prop := ∃ u : F, u ∈ A.K ∧ u ≠ 0 ∧ ‖u‖ < 1

theorem scalar_mem {u : F} (hu : u ∈ A.K) : u ∈ A.ring :=
  A.polynomials.le_topologicalClosure (A.finite_scalar hu)

theorem complete [CompleteSpace F] : CompleteSpace A.ring :=
  A.polynomials.isClosed_topologicalClosure.completeSpace_coe

variable [IsUltrametricDist F]

/-- The scalar uniformiser and its inverse make the closed span a Tate ring. -/
theorem tate (h : A.hasParameter) : IsTateRing A.ring := by
  obtain ⟨u, hu, hn, hlt⟩ := h
  exact A.ring.isTateRing_of_isPseudoUniformizer (Units.mk0 u hn)
    (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hn, hlt⟩)
    (A.scalar_mem hu) (A.scalar_mem (A.K.inv_mem hu))

/-- The subspace norm makes the closed span a uniform Huber ring. -/
theorem uniform (h : A.hasParameter) : IsUniform A.ring := by
  obtain ⟨u, hu, hn, hlt⟩ := h
  have hpu : IsPseudoUniformizer u := isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hn, hlt⟩
  refine isUniform_iff.mpr ?_
  exact (A.ring.isBounded_preimage_subtype
    (IsUniform.isBounded_setOf_isPowerBounded (A := F))).subset fun x hx =>
      (A.ring.isPowerBounded_coe_iff hpu (A.scalar_mem hu)).mpr hx

/-- Tau Ceti's perfectoidness predicate fails for the actual closed subring
of any Gauss model. In characteristic p perfectoidness would give the
missing p-th root of Z. -/
theorem not_perfectoid [CompleteSpace F] [CharP F p] (h : A.hasParameter) (hG : A.Gauss) :
    letI := A.tate h
    letI := A.complete
    ¬ IsPerfectoidTateRing p A.ring := by
  let _ := A.tate h
  let _ := A.complete
  have : CharP A.ring p := (A.ring.subtype.charP_iff A.ring.subtype_injective p).mpr inferInstance
  intro hperf
  have := IsPerfectoidTateRing.perfectRing (p := p) (R := A.ring)
  obtain ⟨x, hx⟩ := surjective_frobenius A.ring p (⟨A.Z.val 1, A.z_mem⟩ : A.ring)
  rw [frobenius_def] at hx
  have he := congrArg A.ring.subtype hx
  rw [map_pow] at he
  exact A.no_root hG ⟨x, he⟩

end Coords
end
end LocalPerfectoid.Sparse
