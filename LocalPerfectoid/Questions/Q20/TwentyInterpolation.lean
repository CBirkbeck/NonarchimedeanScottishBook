module

public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
import Mathlib.Tactic.Ring

/-!
# Interpolation in a split seminormal algebra

An exact collision condition in the ordinary radical, with no topology
or noetherian hypothesis, suffices for membership in the subalgebra.
The induction keeps a multiplier supported on a shrinking set of indices.
-/

@[expose] public section
namespace ScottishTwenty.Split

variable {A ι : Type} [CommRing A] {B : Subalgebra A (ι → A)}

/-- Relative closure under adjoining an element with square and cube in B. -/
def SquareCube (B : Subalgebra A (ι → A)) :=
  ∀ y : ι → A, y ^ 2 ∈ B → y ^ 3 ∈ B → y ∈ B

theorem squareCube_of_swan [IsReduced A] (hs : SwanSeminormal B) : SquareCube B := by
  intro y hs₂ hs₃
  obtain ⟨z, hz, hz'⟩ := hs ⟨_, hs₂⟩ ⟨_, hs₃⟩
      (Subtype.ext (by change ((y) ^ 2) ^ 3 = ((y) ^ 3) ^ 2; rw [← pow_mul (y), ← pow_mul (y)]))
  have he₂ : (z.val) ^ 2 = (y) ^ 2 := congrArg Subtype.val hz
  have he₃ : (z.val) ^ 3 = (y) ^ 3 := congrArg Subtype.val hz'
  have hz₁ : z.val = y := by
      apply sub_eq_zero.mp
      apply IsReduced.eq_zero
      refine ⟨3, ?_⟩
      calc
        _ = 4 * (z.val ^ 3 - (y) ^ 3) - 3 * (z.val + y) * (z.val ^ 2 - (y) ^ 2) := by ring
        _ = 0 := by rw [he₂, he₃]; ring
  exact hz₁ ▸ z.property

theorem of_large_powers (hs : SquareCube B) (y : ι → A) (n : ℕ)
    (h : ∀ m ≥ n, y ^ m ∈ B) : y ∈ B := by
  induction n with
  | zero => simpa using h 1 (by decide)
  | succ n ih =>
    apply ih
    intro m hm
    by_cases he : m = 0
    · simp [he]
    exact hs _ (by rw [← pow_mul]; exact h _ (by omega))
      (by rw [← pow_mul]; exact h _ (by omega))

private theorem divided (x y : ι → A)
    (hy : ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical)
    (k : ι) (m : ℕ) (h : ∀ i, (x i - x k) ∣ (y i - y k) ^ m) :
    ∃ q : ι → A, (∀ i, (y i - y k) ^ (m + 1) = (x i - x k) * q i) ∧
      ∀ i j, q i - q j ∈ (Ideal.span {x i - x j}).radical := by
  choose a ha using h
  let q := fun i ↦ a i * (y i - y k)
  have hq (i) : (y i - y k) ^ (m + 1) = (x i - x k) * q i := by
    rw [pow_succ, ha, mul_assoc]
  refine ⟨q, hq, fun i j ↦ ?_⟩
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro P ⟨hP, hpr⟩
  have hxy (i j) (he : x i - x j ∈ P) : y i - y j ∈ P :=
    hpr.isRadical (Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he))
    (hy i j))
  have hx : x i - x j ∈ P := hP (Ideal.mem_span_singleton_self _)
  by_cases hi : x i - x k ∈ P
  · have hj : x j - x k ∈ P := by simpa only [sub_sub_sub_cancel_left] using P.sub_mem hi hx
    exact P.sub_mem (P.mul_mem_left _ (hxy i k hi)) (P.mul_mem_left _ (hxy j k hj))
  apply Or.resolve_left (hpr.mem_or_mem (x := x i - x k) (y := q i - q j) ?_) hi
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have ex := Ideal.Quotient.eq.mpr hx
  have ey := Ideal.Quotient.eq.mpr (hxy i j hx)
  rw [mul_sub, sub_eq_add_neg, map_add, map_neg, ← hq]
  simp only [map_pow, map_mul, map_sub, ex, ey]
  have he := congrArg (Ideal.Quotient.mk P) (hq j)
  simp only [map_pow, map_mul, map_sub] at he
  rw [he, add_neg_cancel]

variable [Fintype ι]

theorem interpolate_supported (hs : SquareCube B) (x : ι → A) (hx : x ∈ B)
    (s : Finset ι) (w : ι → A) (hw : w ∈ B) (hsupp : ∀ i, i ∉ s → w i = 0)
    (y : ι → A) (hy : ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical) :
    w * y ∈ B := by
  classical
  induction s using Finset.induction_on generalizing w y with
  | empty =>
    have he : w = 0 := funext fun i ↦ hsupp i (by simp)
    simp [he]
  | @insert k s hk ih =>
    let a := algebraMap A (ι → A) (x k)
    let b := algebraMap A (ι → A) (y k)
    have ha : a ∈ B := B.algebraMap_mem _
    have hb : b ∈ B := B.algebraMap_mem _
    suffices h : w * (y - b) ∈ B by
      simpa only [mul_sub, sub_add_cancel] using B.add_mem h (B.mul_mem hw hb)
    have hex (i : ι) : ∃ n : ℕ, x i - x k ∣ (y i - y k) ^ n := by
      obtain ⟨n, hn⟩ := hy i k
      exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
    choose n hn using hex
    apply of_large_powers hs _ (Finset.univ.sup n + 1)
    rintro (_ | m) hm
    · omega
    obtain ⟨q, hq, hq'⟩ := divided x y hy k m fun i ↦ (hn i).trans
      (pow_dvd_pow _ ((Finset.le_sup (f := n) (Finset.mem_univ i)).trans
        (Nat.le_of_succ_le_succ hm)))
    have he : (w * (y - b)) ^ (m + 1) = w ^ (m + 1) * (x - a) * q := by
      ext i
      change (w i * (y i - y k)) ^ (m + 1) = w i ^ (m + 1) * (x i - x k) * q i
      rw [mul_pow, hq, mul_assoc]
    rw [he]
    refine ih _ (B.mul_mem (B.pow_mem hw _) (B.sub_mem hx ha)) ?_ _ hq'
    intro i hi
    change w i ^ (m + 1) * (x i - x k) = 0
    by_cases e : i = k
    · rw [e, sub_self, mul_zero]
    rw [hsupp i (by simp [e, hi]), zero_pow (Nat.succ_ne_zero _), zero_mul]

/-- Any tuple respecting the algebraic collisions of a single member belongs to
the same seminormal subalgebra of a finite power of the base. -/
theorem interpolate (hs : SquareCube B) {x : ι → A} (hx : x ∈ B)
    (y : ι → A) (hy : ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical) :
    y ∈ B := by
  simpa using interpolate_supported hs x hx Finset.univ 1 B.one_mem
    (fun _ h ↦ (h (Finset.mem_univ _)).elim) y hy

end ScottishTwenty.Split
