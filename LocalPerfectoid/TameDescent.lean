module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

/-!
# Descent of minimal polynomials for a single p-basis element

Let E ⊆ F be fields of characteristic p, with E spanned over Eᵖ by the
first p powers of t. If t has no p-th root in F, those powers stay linearly
independent over Fᵖ. Given a polynomial relation for yᵖ over E with y ∈ F,
split each coefficient in this basis. The resulting p polynomial relations
for y have degree no larger than the original, and at least one is nonzero.
This bound gives equality of the minimal polynomials after applying Frobenius
to the coefficients. Iteration proves the desired descent.
-/

open Polynomial Finset

namespace ScottishBookTame

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The first p powers of t are independent over Fᵖ if t is outside Fᵖ. -/
theorem sum_powers_eq_zero (F : Subfield K) (t : K) (ht : t ∈ F)
    (hn : ∀ b : F, (b : K) ^ p ≠ t) (a : Fin p → K) (ha : ∀ i, a i ∈ F)
    (hs : (∑ i, a i ^ p * t ^ i.val) = 0) : ∀ i, a i = 0 := by
  let B := F.map (frobenius K p)
  let u : B := ⟨t ^ p, Subfield.mem_map.mpr ⟨t, ht, rfl⟩⟩
  have hu : ∀ b : B, b ^ p ≠ u := by
    intro b he
    have hb : (b : K) = t := by
      apply frobenius_inj K p
      exact congrArg Subtype.val he
    obtain ⟨z, hz, h⟩ := Subfield.mem_map.mp b.property
    exact hn ⟨z, hz⟩ (h.trans hb)
  have hm : X ^ p - C u = minpoly B t := by
    refine minpoly.eq_of_irreducible_of_monic
      (irreducible_X_pow_sub_C_of_prime Fact.out hu) ?_
      (monic_X_pow_sub_C _ (Fact.out : Nat.Prime p).ne_zero)
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rfl
  have hd : (minpoly B t).natDegree = p := by rw [← hm, natDegree_X_pow_sub_C]
  have hli : LinearIndependent B (fun i : Fin p ↦ t ^ i.val) := by
    rw [← hd]
    exact linearIndependent_pow t
  let g : Fin p → B := fun i ↦ ⟨a i ^ p, Subfield.mem_map.mpr ⟨a i, ha i, rfl⟩⟩
  have hg : ∑ i, g i • t ^ i.val = 0 := hs
  intro i
  apply frobenius_inj K p
  rw [map_zero]
  exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp hli g hg i)

variable (E : Subfield K) (t : E)
    (hgen : ∀ a : E, ∃ c : Fin p → E, a = ∑ i, c i ^ p * t ^ i.val)
    (F : Subfield K) (hEF : E ≤ F) (hn : ∀ b : F, (b : K) ^ p ≠ (t : K))

include hgen hEF hn in
private theorem root_natDegree_le (y : K) (hy : y ∈ F) (P : E[X])
    (hP : P ≠ 0) (he : aeval (y ^ p) P = 0) :
    (minpoly E y).natDegree ≤ P.natDegree := by
  classical
  choose c hc using fun j ↦ hgen (P.coeff j)
  let Q : Fin p → E[X] := fun i ↦
    ∑ j ∈ range (P.natDegree + 1), C (c j i) * X ^ j
  have hq (i : Fin p) : aeval y (Q i) =
      ∑ j ∈ range (P.natDegree + 1), algebraMap E K (c j i) * y ^ j := by
    simp only [Q, _root_.map_sum, _root_.map_mul, _root_.map_pow, aeval_C, aeval_X]
  have hF (i : Fin p) : aeval y (Q i) ∈ F := by
    rw [hq]
    exact sum_mem fun j _ ↦ F.mul_mem (hEF (c j i).property) (F.pow_mem hy _)
  have hz : ∑ i, aeval y (Q i) ^ p * (t : K) ^ i.val = 0 := by
    rw [← he, aeval_eq_sum_range]
    simp_rw [hq, sum_pow_char p, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro j _
    rw [Algebra.smul_def, hc, _root_.map_sum, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_pow, pow_right_comm y j p, _root_.map_mul, _root_.map_pow, _root_.map_pow]
    exact mul_right_comm _ _ _
  have hz' := sum_powers_eq_zero p F t (hEF t.property) hn _ hF hz
  have htop := leadingCoeff_ne_zero.mpr hP
  rw [← coeff_natDegree, hc] at htop
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero htop
  have hQ : Q i ≠ 0 := by
    have hcoeff : (Q i).coeff P.natDegree = c P.natDegree i := by
      simp [Q]
    intro hzero
    rw [hzero, coeff_zero] at hcoeff
    exact hi (by rw [← hcoeff, zero_pow (Fact.out : Nat.Prime p).ne_zero, zero_mul])
  refine (natDegree_le_of_dvd (minpoly.dvd E y (hz' i)) hQ).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

include hgen hEF hn in
/-- Frobenius commutes with forming the minimal polynomial in this extension. -/
theorem root_minpoly (y : K) (hy : y ∈ F) (ha : IsAlgebraic E (y ^ p)) :
    minpoly E (y ^ p) = (minpoly E y).map (frobenius E p) := by
  have hi := ha.isIntegral
  have hy' := (IsAlgebraic.of_pow (Fact.out : Nat.Prime p).pos ha).isIntegral
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    ((minpoly.monic hy').map _) (minpoly.dvd _ _ ?_)
    (natDegree_map_le.trans (root_natDegree_le p E t hgen F hEF hn y hy _
      (minpoly.ne_zero hi) (minpoly.aeval E _)))
  rw [aeval_def, eval₂_map, eval₂_eq_sum_range]
  have hz := congrArg (fun z : K ↦ z ^ p) (minpoly.aeval E y)
  rw [aeval_def, eval₂_eq_sum_range, sum_pow_char, zero_pow (Fact.out : Nat.Prime p).ne_zero] at hz
  refine Eq.trans (sum_congr rfl ?_) hz
  intro j _
  rw [RingHom.comp_apply, frobenius_def, _root_.map_pow, mul_pow, pow_right_comm y p j]

include hgen hEF hn in
/-- If the p-basis of E remains independent in F, the coefficients of the
minimal polynomial of an element in the perfect core of F already lie in
the perfect core of E. -/
theorem minpoly_coeff_descent (x : K) (ha : IsAlgebraic E x)
    (hp : ∀ n : ℕ, ∃ z : F, (z : K) ^ (p ^ n) = x) :
    ∀ j n : ℕ, ∃ b : E, b ^ (p ^ n) = (minpoly E x).coeff j := by
  intro j n
  obtain ⟨z, he⟩ := hp n
  clear hp
  induction n generalizing x with
  | zero => exact ⟨_, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    let y := (z : K) ^ (p ^ n)
    have hy : y ^ p = x := by rwa [pow_succ, pow_mul] at he
    rw [← hy] at ha ⊢
    rw [root_minpoly p E t hgen F hEF hn y (F.pow_mem z.property _) ha, coeff_map, frobenius_def]
    obtain ⟨b, hb⟩ := ih y (IsAlgebraic.of_pow (Fact.out : Nat.Prime p).pos ha) rfl
    exact ⟨b, by rw [pow_succ, pow_mul, hb]⟩

end ScottishBookTame
