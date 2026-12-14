module

public import LocalPerfectoid.Shared.SparseOuter
public import LocalPerfectoid.Shared.Extended

/-!
# A map from the finite outer comparison algebra

Every finite comparison sum lies in the ring obtained from the finite
sparse algebra by inverting PQ. After mapping out, the two signed chart
fractions control any expression satisfying the shifted block identity.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.Sparse.Coords

variable {F E : Type*} [NontriviallyNormedField F] [CommRing E]
    {p : ℕ} [Fact p.Prime] (A : Coords F p)

theorem outer_le_poleRing : A.extended true ≤ A.poleRing := by
  intro x hx
  refine A.expansion_induction true (C := fun y => y ∈ A.poleRing)
    A.poleRing.zero_mem (fun _ _ => A.poleRing.add_mem) ?_ hx
  intro t ht
  rcases eq_or_lt_of_le ht.1.2.2.2.2.2.nonnegative with hz | hp
  · exact A.polynomials_le_poleRing (A.finite_term (ht.2.2 hz.symm))
  · exact A.positive_mem_poleRing ht.1 hp

theorem outer_lift (h : A.ring →+* E) (hPQ : IsUnit (h (A.elP * A.elQ))) :
    ∃ k : A.extended true →+* E, ∀ (x : A.extended true) (a : A.ring),
      (x : F) = (a : F) → k x = h a := by
  obtain ⟨k, hk⟩ := A.poleRing_lift h hPQ
  exact ⟨k.comp (Subring.inclusion A.outer_le_poleRing), fun x a ha => hk _ a ha⟩

theorem mapped_bound (s t : Bool) (h : A.ring →+* E)
    (hP : IsUnit (h A.elP)) (hQ : IsUnit (h A.elQ))
    (k : A.extended true →+* E)
    (hk : ∀ (x : A.extended true) (a : A.ring), (x : F) = (a : F) → k x = h a)
    (B : Subring E) (hb : ∀ x : A.ring, ‖x‖ ≤ 1 → h x ∈ B)
    (hx : h (A.elX s) * ↑hP.unit⁻¹ ∈ B)
    (hy : h (A.elY t) * ↑hQ.unit⁻¹ ∈ B) (x : A.extended true)
    (hshift : ∃ y ∈ A.polynomials, ‖y‖ ≤ 1 ∧ ∃ a b : ℕ,
      (x : F) * A.P.val 1 ^ a * A.Q.val 1 ^ b =
        y * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ a *
          (A.Q.val 1 * A.Y.val (if t then 1 else -1)) ^ b) :
    k x ∈ B := by
  obtain ⟨y, hym, hyn, a, b, heq⟩ := hshift
  let y' : A.ring := ⟨y, A.polynomials.le_topologicalClosure hym⟩
  let P : A.extended true := ⟨A.P.val 1, A.le_outer A.elP_mem_polynomials⟩
  let Q : A.extended true := ⟨A.Q.val 1, A.le_outer A.elQ_mem_polynomials⟩
  have eq := hk (x * P ^ a * Q ^ b) (y' * A.elX s ^ a * A.elY t ^ b) heq
  simp only [map_mul, map_pow, hk P A.elP rfl, hk Q A.elQ rfl] at eq
  have fac : k x = h y' * (h (A.elX s) * ↑hP.unit⁻¹) ^ a *
      (h (A.elY t) * ↑hQ.unit⁻¹) ^ b := by
    apply (hQ.pow b).mul_right_cancel
    apply (hP.pow a).mul_right_cancel
    rw [mul_right_comm (k x), eq]
    have hp : (↑hP.unit⁻¹ : E) * h A.elP = 1 := hP.unit.inv_mul
    have hq : (↑hQ.unit⁻¹ : E) * h A.elQ = 1 := hQ.unit.inv_mul
    have cancel (u z w v : E) (n : ℕ) (e : w * v = 1) :
        u * (z * w) ^ n * v ^ n = u * z ^ n := by
      rw [mul_assoc, ← mul_pow, mul_assoc, e, mul_one]
    rw [cancel _ _ _ _ b hq, mul_right_comm _ _ (h A.elP ^ a), cancel _ _ _ _ a hp]
  rw [fac]
  exact B.mul_mem (B.mul_mem (hb y' hyn) (B.pow_mem hx a)) (B.pow_mem hy b)

end LocalPerfectoid.Sparse.Coords
