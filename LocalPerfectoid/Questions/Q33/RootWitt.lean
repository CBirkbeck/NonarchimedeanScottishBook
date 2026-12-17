module

public import LocalPerfectoid.Questions.Q33.RootApprox
public import LocalPerfectoid.Questions.Q33.WittPrime

/-! # The algebraic perfectoid cover of the Witt ring

At each stage the weighted norm remembers the carries of Witt digits.
Each individual Teichmüller digit times a power of p has a p-th root
in the tower. Truncating at a scale depending on the input gives
relative precision for the resulting approximation.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyThree.WittRoots
open WittVector Finset IsUltrametricDist
variable (p : ℕ) [hp : Fact p.Prime] {S : Type} [CommRing S] [CharP S p]
    [PerfectRing S p] (x : S)

local notation "W" => WittVector p S
local notation "D" => Roots.D0 p W

theorem atom_root (a : W) (i : ℕ) :
    ∃ y : D, y ^ p = algebraMap W D (Witt.atom p a i) := by
  obtain ⟨v, hv⟩ := surjective_frobenius S p (a.teichmullerCoeff i)
  change v ^ p = a.teichmullerCoeff i at hv
  refine ⟨algebraMap W D (teichmuller p v) * Roots.u p W 1 ^ i, ?_⟩
  rw [mul_pow, ← map_pow, ← map_pow, hv, ← pow_mul, Nat.mul_comm, pow_mul,
    Roots.u_pow p W 0, Roots.u_zero, Witt.atom, map_mul, map_pow (algebraMap W D) (p : W),
    map_natCast (algebraMap W D) p]

variable [IsHausdorff (Ideal.span {x}) S] [Nontrivial S]

theorem pos : letI := Witt.normed p x; 0 < ‖(p : W)‖ :=
  (Real.exp_pos _).trans_eq (Witt.prime p x).symm

theorem small : letI := Witt.normed p x; ‖(p : W)‖ < 1 :=
  (Witt.prime p x).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos))

/-- The weighted norm on the tower, before Laurent extension or completion. -/
abbrev normed : NormedCommRing D :=
  letI := Witt.normed p x
  letI := Witt.ultra p x
  Roots.normed p W (pos p x)

theorem ultra : letI := normed p x; IsUltrametricDist D := by
  let := Witt.normed p x
  have := Witt.ultra p x
  exact Roots.ultra p W (pos p x)

theorem normOne : letI := normed p x; NormOneClass D := by
  let := Witt.normed p x
  have := Witt.ultra p x
  have : NormOneClass W := ⟨Witt.one p x⟩
  exact Roots.norm_one_class p W (pos p x)

theorem prime : letI := normed p x; ‖(p : D)‖ = Real.exp (-1) := by
  let := Witt.normed p x
  exact (Roots.gauss_p p W).trans (Witt.prime p x)

theorem prime_pow (z : D) : letI := normed p x; ‖z ^ p‖ = ‖z‖ ^ p := by
  let := Witt.normed p x
  have := Witt.ultra p x
  exact Roots.gauss_pow p W (pos p x) (small p x) (Witt.sep p x) z

theorem norm_map (a : W) : letI := normed p x; ‖algebraMap W D a‖ = Witt.norm p x a := by
  let := Witt.normed p x
  exact Roots.gauss_algebraMap p W a

theorem norm_proj (z : D) : letI := normed p x; Witt.norm p x (Roots.proj p W z) ≤ ‖z‖ := by
  let := Witt.normed p x
  exact Roots.proj_le p W z

theorem approx_base (a : W) : letI := normed p x
    ∃ y : D, ‖y ^ p - algebraMap W D a‖ ≤ ‖(p : D)‖ * Witt.norm p x a := by
  let := Witt.normed p x
  let := normed p x
  have := ultra p x
  have he : ‖(p : D)‖ = ‖(p : W)‖ := Roots.gauss_p p W
  have hl : ‖(p : D)‖ < 1 := he.trans_lt (small p x)
  have hr := Witt.nonneg p x a
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, zero_pow hp.out.ne_zero, sub_zero, norm_zero,
                   Witt.zero, mul_zero]⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha) (small p x)
  let f (i : ℕ) := algebraMap W D (Witt.atom p a i)
  obtain ⟨y, hy⟩ := Roots.approx_sum p (prime_pow p x) hl.le (Iic N) f hr
    (fun i _ ↦ (norm_map p x _).trans_le
      ((Witt.atom_norm p x a i).trans_le (Witt.term_le p x a i)))
    (fun i _ ↦ by
      obtain ⟨t, ht⟩ := atom_root p a i
      exact ⟨t, by rw [ht, show f i = _ from rfl, sub_self, norm_zero]
                   exact mul_nonneg (norm_nonneg _) hr⟩)
  refine ⟨y, ?_⟩
  have hsub := norm_add_le_max (y ^ p - ∑ i ∈ Iic N, f i)
    (∑ i ∈ Iic N, f i - algebraMap W D a)
  rw [sub_add_sub_cancel, norm_sub_rev (∑ i ∈ Iic N, f i)] at hsub
  refine hsub.trans (max_le hy ?_)
  dsimp only [f, Witt.atom]
  rw [← map_sum, ← map_sub, norm_map, he]
  obtain ⟨t, ht⟩ := pow_dvd_sub_sum_teichmullerCoeff a N
  rw [ht]
  refine (Witt.mul p x _ _).trans ((mul_le_of_le_one_right
    (Witt.nonneg p x _) (Witt.le_one p x _)).trans ?_)
  refine (norm_pow_le' (p : W) (Nat.succ_pos N)).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hN.le (pos p x).le

theorem approx (z : D) : letI := normed p x
    ∃ y : D, ‖y ^ p - z‖ ≤ ‖(p : D)‖ * ‖z‖ := by
  let := Witt.normed p x
  have := Witt.ultra p x
  have : NormOneClass W := ⟨Witt.one p x⟩
  let := normed p x
  have he : ‖(p : D)‖ = ‖(p : W)‖ := Roots.gauss_p p W
  rw [he]
  refine Roots.approx p W (pos p x) (small p x).le (fun a ↦ ?_) (prime_pow p x) z
  have hb := approx_base p x a
  rw [he] at hb
  exact hb

end ScottishThirtyThree.WittRoots
end
