module

public import LocalPerfectoid.Questions.Q30.PairStep
public import LocalPerfectoid.Questions.Q30.FreeRoot
public import LocalPerfectoid.Questions.Q30.AmbientRational

/-!
# Passing from scalar words to the full overlap

At a fixed scale, allowed approximants form an additive subgroup stable
under disc shifts. We use this both for bounded differences of sections
and for the image of the full interval with no bound on the source.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc IsUltrametricDist Filter Topology
variable {F : Type} [Field F] {t : ℝ} (S : Shifts t)

theorem fixed_iff (x : Piece F t t) :
    x ∈ fixed F t ↔ ∀ i, s i < t → freeRoot t i x = 0 := by
  constructor
  · intro hx i hi
    apply Subtype.ext
    apply Disc.ext
    intro n
    rw [freeRoot_entry, Subring.coe_zero, map_zero]
    exact hx i hi (n + 1)
  intro hx i hi n
  cases n with
  | zero => exact ((mem_singleton_chart x.val).mp x.property).root_zero i
  | succ n => rw [← freeRoot_entry, hx i hi, Subring.coe_zero, map_zero]

theorem fixed_closed (F : Type) [Field F] (t : ℝ) :
    IsClosed (fixed F t : Set (Piece F t t)) := by
  change IsClosed {x | x ∈ fixed F t}
  simp only [fixed_iff, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (freeRoot_cont t i) continuous_const

theorem derivative_bound (x : Piece F t t) (hx : x ∈ fixed F t) (n i : ℕ) :
    ‖rootOp t i (entry n x.val)‖ ≤ rate S F * ‖x‖ := by
  have hn := mul_nonneg (rate_pos S F).le (norm_nonneg x)
  have h := (mem_singleton_chart x.val).mp x.property
  rcases lt_or_ge (s i) t with hi | hi
  · rw [hx i hi, norm_zero]
    exact hn
  cases n with
  | zero =>
    rw [show rootOp t i (entry 0 x.val) = 0 from h.root_zero i, norm_zero]
    exact hn
  | succ n =>
    rw [show rootOp t i (entry (n + 1) x.val) = _ from (h.2 i hi).2 n]
    exact norm_mul_le_of_le (le_max_right ..) ((D_bound ..).trans (entry_bound n x.val))

variable (H : AddSubgroup (Raw F t t)) (x : Piece F t t)
    (hx : x ∈ fixed F t)
    (step : ∀ z ∈ terms F t, ‖z‖ ≤ ‖x‖ →
      ∃ y ∈ H, ‖C z - y‖ ≤ rate S F * ‖x‖)

include hx step in
theorem coeff_step [CharP F 2] [PerfectRing F 2] (n : ℕ) :
    ∃ y ∈ H, ‖C (entry n x.val) - y‖ ≤ rate S F * ‖x‖ := by
  obtain ⟨k, z, hz, hz', he⟩ := density_near (rate_pos S F) (rate_lt S F).le
    (entry n x.val) (entry_bound n x.val) (derivative_bound S x hx n)
  choose y hy hy' using fun i ↦ step _ (hz i) ((hz' i).trans (entry_bound n x.val))
  refine ⟨∑ i, y i, H.sum_mem (fun i _ ↦ hy i), ?_⟩
  have hb : ‖∑ i, (C (z i) - y i)‖ ≤ rate S F * ‖x‖ :=
    norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (rate_pos S F).le (norm_nonneg x))
      (fun i _ ↦ hy' i)
  rw [Finset.sum_sub_distrib, ← map_sum] at hb
  rw [← sub_add_sub_cancel _ (C (∑ i, z i)), ← map_sub]
  exact (norm_add_le_max _ _).trans (max_le (by rw [norm_C]; exact he) hb)

theorem truncate_bound (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hN : ∀ n ≥ N, ‖entry n x.val‖ ≤ e) :
    ‖x.val - ∑ n ∈ Finset.range N, C (entry n x.val) * X ^ n‖ ≤ e := by
  apply Disc.norm_le
  intro i
  simp only [map_sub, map_sum, entry_C_mul, AmbientBound.entry_pow_X, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split
  · simpa using he
  exact (by simpa using hN i (by omega))

include hx step in
theorem full_step [CharP F 2] [PerfectRing F 2]
    (hshift : ∀ y ∈ H, y * X ∈ H) :
    ∃ y ∈ H, ‖x.val - y‖ ≤ rate S F * ‖x‖ := by
  by_cases hx0 : x = 0
  · exact ⟨0, H.zero_mem, by simp [hx0]⟩
  have hp := mul_pos (rate_pos S F) (norm_pos_iff.mpr hx0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((entry_null x.val).norm.eventually
    (gt_mem_nhds (by simpa using hp : ‖(0 : Fibre F t)‖ < rate S F * ‖x‖)))
  choose y hy hy' using coeff_step S H x hx step
  have hs (v : Raw F t t) (hv : v ∈ H) (n : ℕ) : v * X ^ n ∈ H := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact hshift _ ih
  refine ⟨∑ i ∈ Finset.range N, y i * X ^ i, H.sum_mem (fun i _ ↦ hs _ (hy i) i), ?_⟩
  have he := truncate_bound x N _ hp.le (fun i hi ↦ (hN i hi).le)
  rw [← sub_add_sub_cancel x.val (∑ i ∈ Finset.range N, C (entry i x.val) * X ^ i)]
  refine (norm_add_le_max _ _).trans (max_le he ?_)
  rw [← Finset.sum_sub_distrib]
  apply norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  rw [← sub_mul]
  have hb : ‖(X : Raw F t t) ^ i‖ ≤ 1 := (_root_.norm_pow_le _ _).trans (by simp)
  exact (norm_mul_le_of_le (hy' i) hb).trans (mul_one _).le

end ScottishThirty.Deformation.Range.PairedLift
end
