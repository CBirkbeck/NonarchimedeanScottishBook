module

public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-! # Empty chains with prescribed radii and exact consecutive distances -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

open TauCeti Metric UniformSpace IsUltrametricDist Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The radii of an empty nested chain in a complete field must be bounded
away from zero. Replace every centre by a sufficiently close element of K. -/
private theorem raw_balls (h : ¬ SphericallyCompleteSpace (Completion K)) :
    ∃ (a : ℕ → K) (q : ℕ → ℝ) (d : ℝ), 0 < d ∧ (∀ i, d < q i) ∧
      (∀ t, d < t → ∃ i, q i < t) ∧
      (∀ i j, ‖a i - a j‖ ≤ max (q i) (q j)) ∧
      ¬ ∃ x : K, ∀ i, ‖x - a i‖ ≤ q i := by
  by_contra h'
  apply h
  refine ⟨fun {c q} hq hl ↦ ?_⟩
  by_contra hem
  let d := ⨅ i, q i
  have hlow (i) : d ≤ q i := ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hq j⟩ i
  have hsmall (t) (ht : d < t) : ∃ i, q i < t := by
    by_contra! hh
    exact ht.not_ge (le_ciInf hh)
  have hd : 0 < d := by
    by_contra! hz
    have hc : CauchySeq c := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
      obtain ⟨i, hi⟩ := hsmall ε (hz.trans_lt hε)
      exact ⟨i, fun j hij ↦ lt_of_le_of_lt
        (show dist (c j) (c i) ≤ q i from hl hij (mem_closedBall_self (hq j))) hi⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine hem ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact isClosed_closedBall.mem_of_tendsto hx
      (eventually_atTop.mpr ⟨i, fun j hij ↦ hl hij (mem_closedBall_self (hq j))⟩)
  have hstrict (i) : d < q i := by
    by_contra! hi
    refine hem ⟨c i, Set.mem_iInter.mpr fun j ↦ ?_⟩
    rcases le_total j i with hji | hij
    · exact hl hji (mem_closedBall_self (hq i))
    rw [mem_closedBall, dist_comm]
    exact (show dist (c j) (c i) ≤ q i from
      hl hij (mem_closedBall_self (hq j))).trans (hi.trans (hlow j))
  choose a ha using fun i ↦ Metric.denseRange_iff.mp Completion.denseRange_coe (c i) d hd
  have he (i) : closedBall (c i) (q i) = closedBall (a i : Completion K) (q i) :=
    IsUltrametricDist.closedBall_eq_of_mem
      (show (a i : Completion K) ∈ closedBall (c i) (q i) from
        (dist_comm _ _).trans_le ((ha i).le.trans (hlow i)))
  have hij (i j : ℕ) (hij : i ≤ j) : ‖a j - a i‖ ≤ q i := by
    have hj : (a j : Completion K) ∈ closedBall (c j) (q j) := by
      rw [he]; exact mem_closedBall_self (hq j)
    have hi : (a j : Completion K) ∈ closedBall (c i) (q i) := hl hij hj
    rwa [he, mem_closedBall, Completion.dist_eq, dist_eq_norm] at hi
  apply h'
  refine ⟨a, q, d, hd, hstrict, hsmall, fun i j ↦ ?_, ?_⟩
  · rcases le_total i j with hle | hle
    · rw [norm_sub_rev]
      exact (hij i j hle).trans (le_max_left _ _)
    exact (hij j i hle).trans (le_max_right _ _)
  · rintro ⟨x, hx⟩
    refine hem ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [he, mem_closedBall, Completion.dist_eq, dist_eq_norm]
    exact hx i

/-- Prescribe any strictly decreasing sequence of radii with positive limit.
Match the infima by scaling. For each new radius, choose an original ball of
smaller radius and shift its centre by an element of exactly the new norm. -/
theorem empty_balls (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)
    (h : ¬ SphericallyCompleteSpace (Completion K))
    (r : ℕ → ℝ) (s : ℝ) (hs : 0 < s) (h0 : r 0 < 1) (hr : StrictAnti r)
    (hl : Tendsto r atTop (𝓝 s)) :
    ∃ y : ℕ → K, (∀ i, ‖y i‖ ≤ 1) ∧ (∀ i, ‖y (i + 1) - y i‖ = r i) ∧
      ¬ ∃ x : K, ∀ i, ‖x - y i‖ ≤ r i := by
  obtain ⟨a, q, d, hd, hq, hsmall, hpair, hem⟩ := raw_balls h
  obtain ⟨w, hw⟩ := hK _ (div_pos hs hd)
  have hw' : 0 < ‖w‖ := (div_pos hs hd).trans_eq hw.symm
  have hwd : ‖w‖ * d = s := hw ▸ div_mul_cancel₀ _ hd.ne'
  have hsr (i) : s < r i :=
    (hr.antitone.le_of_tendsto hl (i + 1)).trans_lt (hr (Nat.lt_succ_self i))
  choose m hm using fun i ↦ hsmall (r i / ‖w‖)
    ((lt_div_iff₀ hw').mpr (by rw [mul_comm, hwd]; exact hsr i))
  have hmr (i) : ‖w‖ * q (m i) < r i := by
    rw [mul_comm]
    exact (lt_div_iff₀ hw').mp (hm i)
  choose t ht using fun i ↦ hK _ (hs.trans (hsr i))
  let b := fun i ↦ w * (a i - a (m 0))
  have hb (i j) : ‖b i - b j‖ ≤ max (‖w‖ * q i) (‖w‖ * q j) := by
    dsimp only [b]
    rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, ← mul_max_of_nonneg _ _ hw'.le]
    exact mul_le_mul_of_nonneg_left (hpair i j) hw'.le
  refine ⟨fun i ↦ b (m i) + t i, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hi := (hr.antitone (Nat.zero_le i)).trans h0.le
    have hb0 := hb (m i) (m 0)
    rw [show b (m 0) = 0 from by simp [b], sub_zero] at hb0
    exact (norm_add_le_max _ _).trans (max_le
      (hb0.trans (max_le ((hmr i).le.trans hi) ((hmr 0).le.trans h0.le))) ((ht i).trans_le hi))
  · have hi := hr (Nat.lt_succ_self i)
    have hdiff := (hb (m (i + 1)) (m i)).trans_lt (max_lt ((hmr _).trans hi) (hmr i))
    have ht' : ‖t (i + 1)‖ < ‖ - t i‖ := by rw [ht, norm_neg, ht]; exact hi
    have he : ‖t (i + 1) - t i‖ = r i := by
      rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm ht'.ne,
        max_eq_right ht'.le, norm_neg, ht]
    rw [add_sub_add_comm, norm_add_eq_max_of_norm_ne_norm (hdiff.trans_eq he.symm).ne,
      he, max_eq_right hdiff.le]
  · rintro ⟨x, hx⟩
    refine hem ⟨x / w + a (m 0), fun i ↦ ?_⟩
    have hsi : s < ‖w‖ * q i := hwd.symm.trans_lt (mul_lt_mul_of_pos_left (hq i) hw')
    obtain ⟨n, hn⟩ := (hl.eventually_lt_const hsi).exists
    have hn' : ‖x - b (m n)‖ ≤ r n := by
      have hu := norm_add_le_max (x - (b (m n) + t n)) (t n)
      rw [sub_add_eq_sub_sub, sub_add_cancel, ← sub_add_eq_sub_sub, ht] at hu
      exact hu.trans (max_le (hx n) le_rfl)
    have hxi : ‖x - b i‖ ≤ ‖w‖ * q i := by
      have hu := norm_add_le_max (x - b (m n)) (b (m n) - b i)
      rw [sub_add_sub_cancel] at hu
      exact hu.trans (max_le (hn'.trans hn.le)
        ((hb _ _).trans (max_le ((hmr n).le.trans hn.le) le_rfl)))
    apply le_of_mul_le_mul_left _ hw'
    rw [← norm_mul, ← sub_sub_eq_add_sub, mul_sub, mul_div_cancel₀ _ (norm_pos_iff.mp hw')]
    exact hxi

end ScottishFifteen
end
