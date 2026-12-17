module
public import LocalPerfectoid.Questions.Q33.WittPrime
public import TauCeti.RingTheory.Huber.Adic

/-! # Comparing the Gauss norm with the two-generator adic topology -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Witt
open WittVector Topology Filter

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
    (x : S)
local notation "W" => WittVector p S

def ideal : Ideal W := Ideal.span {(p : W), teichmuller p x}

theorem small {n : ℕ} {a : W} (ha : norm p x a < Real.exp (-(n : ℝ))) :
    a ∈ ideal p x ^ n := by
  have hp : (p : W) ∈ ideal p x := Ideal.subset_span (Set.mem_insert _ _)
  have hx : teichmuller p x ∈ ideal p x :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨b, hb⟩ := pow_dvd_sub_sum_teichmullerCoeff a n
  rw [sub_eq_iff_eq_add.mp hb]
  apply Ideal.add_mem
  · apply Ideal.mul_mem_right
    exact Ideal.pow_le_pow_right (by omega : n ≤ n + 1) (Ideal.pow_mem_pow hp _)
  apply Ideal.sum_mem
  intro i hi
  have hin := Finset.mem_Iic.mp hi
  have hw : Weight.norm p x (a.teichmullerCoeff i) < Real.exp (-((n - i : ℕ) : ℝ)) := by
    have h := (term_le p x a i).trans_lt ha
    rw [term, ← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h
    rwa [Nat.cast_sub hin, neg_sub, show (i : ℝ) - n = -(n : ℝ) - -i by ring]

  have hdiv := map_dvd (teichmuller p) (Weight.dvd_of_lt_exp p x hw)
  rw [map_pow] at hdiv
  have hd := Ideal.mem_of_dvd _ hdiv (Ideal.pow_mem_pow hx (n - i))
  have h := Ideal.mul_mem_mul hd (Ideal.pow_mem_pow hp i)
  rwa [← pow_add, Nat.sub_add_cancel hin] at h

/-- One additional unit of weight suffices for every power. -/
theorem small_le {n : ℕ} {a : W} (ha : norm p x a ≤ Real.exp (-((n + 1 : ℕ) : ℝ))) :
    a ∈ ideal p x ^ n :=
  small p x (ha.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg (by simp))))

theorem norm_x_le : norm p x (teichmuller p x) ≤ Real.exp (-1) := by
  rw [teich]
  simpa only [Nat.cast_one] using Weight.le_exp p (a := x) (x := x) (m := 1) (by simp)

theorem norm_of_mem {a : W} (ha : a ∈ ideal p x) : norm p x a ≤ Real.exp (-1) := by
  obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.mp ha
  refine (add p x _ _).trans (max_le ?_ ?_)
  · exact (mul p x _ _).trans
      ((mul_le_of_le_one_left (nonneg p x _) (le_one p x _)).trans (norm_p_le p x))
  · exact (mul p x _ _).trans
      ((mul_le_of_le_one_left (nonneg p x _) (le_one p x _)).trans (norm_x_le p x))

theorem norm_of_mem_pow {n : ℕ} {a : W} (ha : a ∈ ideal p x ^ n) :
    norm p x a ≤ Real.exp (-(n : ℝ)) := by
  induction n generalizing a with
  | zero => simpa only [Nat.cast_zero, neg_zero, Real.exp_zero] using le_one p x a
  | succ n ih =>
    rw [pow_succ] at ha
    rw [Nat.cast_succ, neg_add, Real.exp_add]
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      exact (mul p x _ _).trans (mul_le_mul (ih hb) (norm_of_mem p x hc)
        (nonneg p x _) (Real.exp_pos _).le)
    · intro b c hb hc
      exact (add p x b c).trans (max_le hb hc)

open TauCeti.Huber

omit [CharP S p] [PerfectRing S p] in
theorem fg : (ideal p x).FG := Submodule.fg_span (by simp)

section
variable [IsHausdorff (Ideal.span {x}) S]

/-- The norm topology is the actual adic topology downstairs. -/
theorem isAdic :
    letI := normed p x
    IsAdic (ideal p x) := by
  let _ := normed p x
  rw [isAdic_iff]
  constructor
  · intro n
    apply AddSubgroup.isOpen_of_mem_nhds (g := 0) (ideal p x ^ n).toAddSubgroup
    refine Metric.mem_nhds_iff.mpr ⟨_, Real.exp_pos (-(n : ℝ)), ?_⟩
    intro a ha
    rw [Metric.mem_ball, dist_zero_right] at ha
    exact small p x ha
  · intro s hs
    obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (gt_mem_nhds hε)).exists
    refine ⟨n, fun a ha ↦ hh ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_of_mem_pow p x ha).trans_lt hn

theorem huber :
    letI := normed p x
    IsHuberRing W := by
  let _ := normed p x
  exact isHuberRing_of_isAdic (ideal p x) (isAdic p x) (fg p x)

end
theorem complete [IsAdicComplete (Ideal.span {x}) S] :
    letI := normed p x
    CompleteSpace W := by
  let _ := normed p x
  exact ((isAdic p x).isAdicComplete_iff.mp
    (WittVector.isAdicComplete_span_p_teichmuller x)).1

end ScottishThirtyThree.Witt
end
