module

public import LocalPerfectoid.Questions.Q27.Single

/-! # The tail retraction and its norm estimates -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open ScottishTwenty.Shell Filter Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)]

def mask (n : ℕ) : Seq K E := 1 - ∑ i ∈ Finset.range n, single K E i 1

@[simp] theorem lim_mask (n : ℕ) : lim K E (mask K E n) = 1 := by simp [mask]

theorem eval_mask (n i : ℕ) : eval K E i (mask K E n) = if i < n then 0 else 1 := by
  rw [mask,map_sub,map_one,map_sum]
  by_cases h : i < n
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
  · rw [ite_eq_right h,Finset.sum_eq_zero,sub_zero]
    intro j hj
    exact eval_single_ne K E i j (fun he ↦ h (he.symm ▸ Finset.mem_range.mp hj)) _

def trim (n : ℕ) (x : Seq K E) : Seq K E :=
  mask K E n * x + (1 - mask K E n) * constants K E (lim K E x)

theorem eval_trim (n : ℕ) (x : Seq K E) (i : ℕ) :
    eval K E i (trim K E n x) =
      if i < n then algebraMap K (E i) (lim K E x) else eval K E i x := by
  simp only [trim,map_add,map_mul,map_sub,map_one,eval_constants,eval_mask]
  split_ifs <;> simp

/-- Replace all coordinates before n by the limiting scalar. -/
def cut (n : ℕ) : Seq K E →+* Seq K E where
  toFun := trim K E n
  map_one' := by
    apply ext K E _ (by simp [trim])
    intro i; simp [eval_trim]
  map_zero' := by
    apply ext K E _ (by simp [trim])
    intro i; simp [eval_trim]
  map_add' _ _ := by
    apply ext K E _ (by simp [trim])
    intro i; simp only [map_add,eval_trim]; split_ifs <;> rfl
  map_mul' _ _ := by
    apply ext K E _ (by simp [trim])
    intro i; simp only [map_mul,eval_trim]; split_ifs <;> rfl

theorem eval_cut (n : ℕ) (x : Seq K E) (i : ℕ) :
    eval K E i (cut K E n x) =
      if i < n then algebraMap K (E i) (lim K E x) else eval K E i x :=
  eval_trim K E n x i

@[simp] theorem lim_cut (n : ℕ) (x : Seq K E) :
    lim K E (cut K E n x) = lim K E x := by
  change lim K E (trim K E n x) = _
  simp [trim]

theorem mask_cut (n : ℕ) (x : Seq K E) :
    mask K E n * cut K E n x = mask K E n * x := by
  apply ext K E _ (by simp)
  intro i; simp only [map_mul,eval_mask,eval_cut]; split_ifs <;> simp

theorem cut_continuous (n : ℕ) : Continuous (cut K E n) := by
  change Continuous (trim K E n)
  exact (continuous_const.mul continuous_id).add (continuous_const.mul
    ((constants_continuous K E).comp (lim_continuous K E)))

theorem cut_close (x : Seq K E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖cut K E n x - constants K E (lim K E x)‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((converges K E x).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (norm_le K E (fun i ↦ ?_) ?_) (half_lt_self hε)
  · rw [map_sub,eval_cut,eval_constants]
    split_ifs with h
    · simpa using (half_pos hε).le
    · exact (hN i (hn.trans (le_of_not_gt h))).le
  · simpa using (half_pos hε).le

end ScottishTwentySeven
