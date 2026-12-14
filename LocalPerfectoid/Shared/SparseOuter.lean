module

public import LocalPerfectoid.Shared.SparseShift
public import LocalPerfectoid.Shared.Common
import Mathlib.Tactic.Ring
public import LocalPerfectoid.Shared.SparseElements

/-!
# The finite outer comparison

Inverting PQ inside the ambient field gives a common domain on which one
can work with the finite comparison algebra and the original chart map.
The lift is constructed by clearing denominators. Its compatibility also
holds on the intersection with the closed original algebra.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.Sparse.Coords

variable {F E : Type*} [NontriviallyNormedField F] [CommRing E]

private theorem lift_of_clear (R S : Subring F) (z : R)
    (clear : ∀ x : S, ∃ (n : ℕ) (a : R), (x : F) * (z : F) ^ n = (a : F))
    (h : R →+* E) (hz : IsUnit (h z)) :
    ∃ k : S →+* E, ∀ (x : S) (a : R), (x : F) = (a : F) → k x = h a := by
  have exists_val (x : S) :
      ∃ v : E, ∀ (n : ℕ) (a : R), (x : F) * (z : F) ^ n = (a : F) →
        v * h z ^ n = h a := by
    obtain ⟨m, b, hb⟩ := clear x
    obtain ⟨w, hw⟩ := (hz.pow m).exists_left_inv
    refine ⟨h b * w, fun n a ha => ?_⟩
    have eq : b * z ^ n = a * z ^ m := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_pow, ← hb, ← ha]
      ring
    apply (hz.pow m).mul_right_cancel
    rw [mul_right_comm, mul_assoc (h b), hw, mul_one]
    simpa only [map_mul, map_pow] using congrArg h eq
  choose k hk using exists_val
  have agree (x : S) (a : R) (e : (x : F) = (a : F)) : k x = h a := by
    simpa only [pow_zero, mul_one] using hk x 0 a (by simpa using e)
  refine ⟨{ toFun := k
            map_zero' := (agree 0 0 rfl).trans (map_zero h)
            map_one' := (agree 1 1 rfl).trans (map_one h)
            map_add' := ?_
            map_mul' := ?_ }, agree⟩
  · intro x y
    obtain ⟨m, a, ha⟩ := clear x
    obtain ⟨n, b, hb⟩ := clear y
    apply (hz.pow (m+n)).mul_right_cancel
    rw [hk (x * y) (m+n) (a * b) (by
      simp only [Subring.coe_mul, ← ha, ← hb, pow_add]
      ring)]
    rw [map_mul, pow_add, mul_mul_mul_comm (k x), hk x m a ha, hk y n b hb]
  · intro x y
    obtain ⟨m, a, ha⟩ := clear x
    obtain ⟨n, b, hb⟩ := clear y
    apply (hz.pow (m+n)).mul_right_cancel
    rw [hk (x + y) (m+n) (a * z ^ n + b * z ^ m) (by
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, ← ha, ← hb,
        pow_add, add_mul]
      ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, pow_add,
      ← mul_assoc (k x), hk x m a ha, mul_comm (h z ^ m) (h z ^ n),
      ← mul_assoc (k y), hk y n b hb]

variable {p : ℕ} [Fact p.Prime] (A : Coords F p)

/-- The finite sparse algebra with the product PQ inverted inside F. -/
def poleRing : Subring F where
  carrier := {x | ∃ n : ℕ, x * (A.P.val 1 * A.Q.val 1) ^ n ∈ A.polynomials}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [neg_mul]; exact A.polynomials.neg_mem hn⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact A.polynomials.mul_mem hm hn⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    have hz := A.polynomials.mul_mem A.elP_mem_polynomials A.elQ_mem_polynomials
    refine ⟨m+n, ?_⟩
    rw [pow_add, add_mul, ← mul_assoc, ← mul_assoc, mul_right_comm y]
    exact A.polynomials.add_mem (A.polynomials.mul_mem hm (A.polynomials.pow_mem hz n))
      (A.polynomials.mul_mem hn (A.polynomials.pow_mem hz m))

theorem polynomials_le_poleRing : A.polynomials ≤ A.poleRing :=
  fun _ hx => ⟨0, by simpa using hx⟩

/-- The lift agrees with the chart map on the entire intersection. -/
theorem poleRing_lift (h : A.ring →+* E) (hPQ : IsUnit (h (A.elP * A.elQ))) :
    ∃ k : A.poleRing →+* E, ∀ (x : A.poleRing) (a : A.ring),
      (x : F) = (a : F) → k x = h a := by
  apply lift_of_clear A.ring A.poleRing (A.elP * A.elQ) _ h hPQ
  intro x
  obtain ⟨n, hn⟩ := x.property
  exact ⟨n, ⟨_, A.polynomials.le_topologicalClosure hn⟩, rfl⟩

/-- An integral shift on each axis simultaneously removes the poles in the
degree-positive monomial. Only powers of the two signed chart fractions
are used. -/
theorem outer_factor (s t : Bool) {u : Term F} (hu : A.grid u) (hd : 0 < u.d) :
    ∃ w : Term F, A.allowed w ∧ w.c = u.c ∧ ∃ a b : ℕ,
      A.value u * A.P.val 1 ^ a * A.Q.val 1 ^ b =
        A.value w * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ a *
          (A.Q.val 1 * A.Y.val (if t then 1 else -1)) ^ b := by
  obtain ⟨hc, hm, hn, hi, hj, he⟩ := hu
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := integral_shift hp he hd hm hi s 0
  obtain ⟨b, hb⟩ := integral_shift hp he hd hn hj t 0
  simp only [Nat.cast_zero, sub_zero] at ha hb
  refine ⟨⟨u.c, u.m, u.n, u.i - a * (if s then 1 else -1),
    u.j - b * (if t then 1 else -1), u.d⟩, ⟨hc, ha, hb⟩, rfl, a, b, ?_⟩
  simp only [value, coeff, mul_pow]
  rw [← A.X.sub_mul_signed_pow hi a s, ← A.Y.sub_mul_signed_pow hj b t]
  ring

/-- Every positive-degree comparison monomial belongs to the localization
of the finite sparse algebra at PQ. -/
theorem positive_mem_poleRing {t : Term F} (ht : A.grid t) (hd : 0 < t.d) :
    A.value t ∈ A.poleRing := by
  obtain ⟨w, hw, _, a, b, eq⟩ := A.outer_factor true true ht hd
  have hw' : A.value w ∈ A.polynomials := A.finite_term hw
  have h := A.polynomials.mul_mem
    (A.polynomials.mul_mem hw' (A.polynomials.pow_mem (A.elX_mem_polynomials true) a))
    (A.polynomials.pow_mem (A.elY_mem_polynomials true) b)
  rw [← eq] at h
  refine ⟨a + b, ?_⟩
  have e : A.value t * (A.P.val 1 * A.Q.val 1) ^ (a + b) =
      A.value t * A.P.val 1 ^ a * A.Q.val 1 ^ b * A.P.val 1 ^ b * A.Q.val 1 ^ a := by
    rw [pow_add, mul_pow, mul_pow]
    ring
  rw [e]
  exact A.polynomials.mul_mem
    (A.polynomials.mul_mem h (A.polynomials.pow_mem A.elP_mem_polynomials b))
    (A.polynomials.pow_mem A.elQ_mem_polynomials a)

/-- Norm-one version of the outer factorization, with denominators cleared. -/
theorem outer_equation (hunit : A.UnitNorms) (s t : Bool) {m n i j d : ℚ}
    (hm : InGrid p m) (hn : InGrid p n) (hi : InGrid p i) (hj : InGrid p j)
    (hd : Degree p d) (hd' : 0 < d) :
    ∃ x ∈ A.polynomials, ‖x‖ = 1 ∧ ∃ a b : ℕ,
      A.value ⟨1,m,n,i,j,d⟩ * A.P.val 1 ^ a * A.Q.val 1 ^ b =
        x * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ a *
          (A.Q.val 1 * A.Y.val (if t then 1 else -1)) ^ b := by
  obtain ⟨w, hw, hc, eq⟩ := A.outer_factor s t (u := ⟨1,m,n,i,j,d⟩)
    ⟨A.K.one_mem, hm, hn, hi, hj, hd⟩ hd'
  refine ⟨A.value w, A.finite_term hw, ?_, eq⟩
  rw [hunit.norm_value w (A.allowed_grid (Fact.out : p.Prime).two_le hw), hc]
  exact norm_one

end LocalPerfectoid.Sparse.Coords
