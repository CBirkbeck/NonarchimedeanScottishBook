module

public import LocalPerfectoid.Questions.Q25.ApproxHeight
public import TauCeti.RingTheory.Affinoid.ValueGroup

/-! # Orthogonality from linear independence on the special fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A)

local notation "s" => supSeminorm K
local notation "R" => powerBoundedSubring A
local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

omit [IsUltrametricDist A] [CompleteSpace A] in
include hA in
/-- To normalise x of positive spectral seminorm, multiply by a scalar
times a power of x itself. No divisibility of the value group is needed. -/
theorem normalise (x : A) (hx : 0 < s x) :
    ∃ a : A, s (a * x) = 1 ∧ s a * s x = 1 := by
  obtain ⟨m, hm, h⟩ := hA.exists_supSeminorm_smul_pow_eq_one
  obtain ⟨c, hc⟩ := h x hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine ⟨(c : K) • x ^ n, by rw [smul_mul_assoc, ← pow_succ]; exact hc, ?_⟩
  rw [supSeminorm_smul, mul_assoc]
  rw [supSeminorm_smul, supSeminorm_pow x (Nat.succ_ne_zero _), pow_succ] at hc
  by_cases hn : n = 0
  · rw [hn, pow_zero] at hc ⊢
    have : Nontrivial A := nontrivial_of_ne x 0 (fun h ↦ by
      rw [h, supSeminorm_zero] at hx; exact lt_irrefl _ hx)
    rwa [supSeminorm_one]
  · rwa [supSeminorm_pow x hn]

include hA in
theorem unit_norm (x : R) (hx : r x ≠ 0) : s (x : A) = 1 :=
  le_antisymm (hA.isPowerBounded_iff_supSeminorm_le_one.mp
    (mem_powerBoundedSubring.mp x.property))
    (not_lt.mp fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mpr h)))

include hA in
/-- An element with regular reduction acts isometrically for the spectral seminorm. -/
theorem isometric (h : R) (hh : IsLeftRegular (r h)) (x : A) : s ((h : A) * x) = s x := by
  have hle := (hA.supSeminorm_mul_le (h : A) x).trans (mul_le_of_le_one_left
    (supSeminorm_nonneg _) (hA.isPowerBounded_iff_supSeminorm_le_one.mp
      (mem_powerBoundedSubring.mp h.property)))
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨a, ha, hax⟩ := normalise hA x ((supSeminorm_nonneg _).trans_lt hlt)
  let y : R := ⟨a * x, mem_powerBoundedSubring.mpr
    (hA.isPowerBounded_iff_supSeminorm_le_one.mpr ha.le)⟩
  have hn : r y ≠ 0 := fun h ↦ (lt_irrefl 1)
    (ha ▸ hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hne : r (h * y) ≠ 0 := fun he ↦ hn
    (hh (by change r h * r y = r h * 0; rw [mul_zero, ← map_mul, he]))
  have hpos : 0 < s a := pos_of_mul_pos_left (hax.symm ▸ zero_lt_one) (supSeminorm_nonneg _)
  have he : s (a * ((h : A) * x)) = 1 := by
    rw [mul_left_comm]
    exact unit_norm hA _ hne
  have hl := (hA.supSeminorm_mul_le a _).trans_lt (mul_lt_mul_of_pos_left hlt hpos)
  rw [hax, he] at hl
  exact lt_irrefl _ hl

variable [Fintype I]

include hA in
/-- Residual power-independence implies orthogonality over the corresponding
power subring, with no distinguished presentation and no chosen norm on it. -/
theorem orthogonal {q : ℕ} (hq : q ≠ 0) (t : I → R)
    (ht : ∀ z : I → D, (∑ i, (z i) ^ q * r (t i)) = 0 → ∀ i, z i = 0)
    (y : I → A) (i : I) : s ((y i) ^ q) ≤ s (∑ j, (y j) ^ q * (t j : A)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j ↦ s (y j)) ⟨i, Finset.mem_univ i⟩
  have hmax (j : I) : s (y j) ≤ s (y k) := hk j (Finset.mem_univ j)
  rw [supSeminorm_pow _ hq]
  refine (pow_le_pow_left₀ (supSeminorm_nonneg _) (hmax i) q).trans (not_lt.mp fun hlt ↦ ?_)
  have hpos : 0 < s (y k) := (supSeminorm_nonneg _).lt_of_ne (by
    intro he
    rw [← he, zero_pow hq] at hlt
    exact hlt.not_ge (supSeminorm_nonneg _))
  obtain ⟨a, ha, hak⟩ := normalise hA _ hpos
  have hpos' : 0 < s a := pos_of_mul_pos_left (hak.symm ▸ zero_lt_one) hpos.le
  let z (j : I) : R := ⟨a * y j, mem_powerBoundedSubring.mpr
    (hA.isPowerBounded_iff_supSeminorm_le_one.mpr
      ((hA.supSeminorm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (hmax j) hpos'.le).trans_eq hak)))⟩
  have hlt' : s (a ^ q * ∑ j, (y j) ^ q * (t j : A)) < 1 := by
    apply (hA.supSeminorm_mul_le _ _).trans_lt
    rw [supSeminorm_pow _ hq]
    apply (mul_lt_mul_of_pos_left hlt (pow_pos hpos' _)).trans_eq
    rw [← mul_pow, hak, one_pow]
  have he : r (∑ j, z j ^ q * t j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mpr
    change s ((powerBoundedSubring A).subtype (∑ j, z j ^ q * t j)) < 1
    simpa only [z, map_sum, map_mul, map_pow, Subring.coe_subtype, mul_pow, mul_assoc,
      Finset.mul_sum] using hlt'
  simp only [map_sum, map_mul, map_pow] at he
  have hn : s (a * y k) < 1 := hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (ht (fun j ↦ r (z j)) he k))
  exact hn.not_ge ha.ge

end ScottishTwentyFive.Eventual.EqualChar
end
