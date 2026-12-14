module

public import LocalPerfectoid.Shared.SparseAnalytic

/-!
# Degree-zero coordinates of the sparse ring

The elements denoted by X and Y in the chart data are the numerators
P X^σ and Q Y^τ. The fractions themselves belong to the corresponding
localisations.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.Sparse.Coords

variable {p : ℕ} [Fact p.Prime] {F : Type*} [NontriviallyNormedField F]
    (A : Coords F p)

theorem PX_mem_polynomials {i : ℚ} (hi : InGrid p i) (hlo : -1 ≤ i) (hhi : i ≤ 1) :
    A.P.val 1 * A.X.val i ∈ A.polynomials := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have h := A.finite_term (t := ⟨1,1,0,i,0,0⟩) ⟨A.K.one_mem,
    Mem.cone hu hi hlo hhi, Mem.cone hz hz (by simp) (by simp)⟩
  change A.finite _
  simpa [value, coeff, Powers.zero] using h

theorem QY_mem_polynomials {i : ℚ} (hi : InGrid p i) (hlo : -1 ≤ i) (hhi : i ≤ 1) :
    A.Q.val 1 * A.Y.val i ∈ A.polynomials := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have h := A.finite_term (t := ⟨1,0,1,0,i,0⟩) ⟨A.K.one_mem,
    Mem.cone hz hz (by simp) (by simp), Mem.cone hu hi hlo hhi⟩
  change A.finite _
  simpa [value, coeff, Powers.zero] using h

theorem PX_mem {i : ℚ} (hi : InGrid p i) (hlo : -1 ≤ i) (hhi : i ≤ 1) :
    A.P.val 1 * A.X.val i ∈ A.ring :=
  A.polynomials.le_topologicalClosure (A.PX_mem_polynomials hi hlo hhi)

theorem QY_mem {i : ℚ} (hi : InGrid p i) (hlo : -1 ≤ i) (hhi : i ≤ 1) :
    A.Q.val 1 * A.Y.val i ∈ A.ring :=
  A.polynomials.le_topologicalClosure (A.QY_mem_polynomials hi hlo hhi)

theorem elP_mem_polynomials : A.P.val 1 ∈ A.polynomials := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  simpa [Powers.zero] using A.PX_mem_polynomials hz (by decide) (by decide)

theorem elQ_mem_polynomials : A.Q.val 1 ∈ A.polynomials := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  simpa [Powers.zero] using A.QY_mem_polynomials hz (by decide) (by decide)

def elP : A.ring :=
  ⟨A.P.val 1, by
    have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
    simpa [Powers.zero] using A.PX_mem hz (by decide) (by decide)⟩

def elQ : A.ring :=
  ⟨A.Q.val 1, by
    have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
    simpa [Powers.zero] using A.QY_mem hz (by decide) (by decide)⟩

omit [Fact p.Prime] in
theorem sign_grid (p : ℕ) (s : Bool) : InGrid p (if s then 1 else -1) := by
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  cases s
  · exact hu.neg
  · exact hu

theorem elX_mem_polynomials (s : Bool) :
    A.P.val 1 * A.X.val (if s then 1 else -1) ∈ A.polynomials :=
  A.PX_mem_polynomials (sign_grid p s) (by cases s <;> decide) (by cases s <;> decide)

theorem elY_mem_polynomials (s : Bool) :
    A.Q.val 1 * A.Y.val (if s then 1 else -1) ∈ A.polynomials :=
  A.QY_mem_polynomials (sign_grid p s) (by cases s <;> decide) (by cases s <;> decide)

def elX (s : Bool) : A.ring :=
  ⟨A.P.val 1 * A.X.val (if s then 1 else -1),
    A.PX_mem (sign_grid p s) (by cases s <;> decide) (by cases s <;> decide)⟩

def elY (s : Bool) : A.ring :=
  ⟨A.Q.val 1 * A.Y.val (if s then 1 else -1),
    A.QY_mem (sign_grid p s) (by cases s <;> decide) (by cases s <;> decide)⟩

@[simp] theorem coe_elP : (A.elP : F) = A.P.val 1 := rfl
@[simp] theorem coe_elQ : (A.elQ : F) = A.Q.val 1 := rfl
@[simp] theorem coe_elX (s : Bool) :
    (A.elX s : F) = A.P.val 1 * A.X.val (if s then 1 else -1) := rfl
@[simp] theorem coe_elY (s : Bool) :
    (A.elY s : F) = A.Q.val 1 * A.Y.val (if s then 1 else -1) := rfl

theorem elX_mul : A.elX true * A.elX false = A.elP ^ 2 := by
  apply Subtype.ext
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  change A.P.val 1 * A.X.val 1 * (A.P.val 1 * A.X.val (-1)) = A.P.val 1 ^ 2
  rw [mul_mul_mul_comm, ← A.X.add hu hu.neg, add_neg_cancel, A.X.zero, mul_one, sq]

theorem elY_mul : A.elY true * A.elY false = A.elQ ^ 2 := by
  apply Subtype.ext
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  change A.Q.val 1 * A.Y.val 1 * (A.Q.val 1 * A.Y.val (-1)) = A.Q.val 1 ^ 2
  rw [mul_mul_mul_comm, ← A.Y.add hu hu.neg, add_neg_cancel, A.Y.zero, mul_one, sq]

end LocalPerfectoid.Sparse.Coords

