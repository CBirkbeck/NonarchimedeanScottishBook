module

public import LocalPerfectoid.Questions.Q30.PairSum

/-!
# Surjectivity on the common kernel of the free derivatives

The domain used for geometric iteration is the closed preimage of the
common kernel. Neither density of restriction nor the open mapping
theorem is needed to construct the preimages.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc IsUltrametricDist
variable {F : Type} [Field F] {l r t : ℝ}

def variableX (F : Type) [Field F] (l r : ℝ) : Piece F l r := by
  refine ⟨X, ?_⟩
  intro t hl hr
  have e (n) : atRadius hl hr (X : Raw F l r) n = if n = 1 then 1 else 0 := by
    rw [atRadius, entry_X]
    split <;> simp
  have hr₀ (n i : ℕ) : rootOp t i (atRadius hl hr (X : Raw F l r) n) = 0 := by
    rw [e]
    split
    · simpa only [term_one] using rootOp_mono (F := F) t i 0
    exact map_zero _
  constructor
  · intro n
    rw [Low]
    intro i
    rw [hr₀]
    exact low_zero _ _
  intro i hi
  refine ⟨hr₀ 0 i, fun n ↦ ?_⟩
  rw [hr₀, e]
  have hδ : δ (F := F) i hi 1 = 0 := by simpa only [term_one] using δ_mono (F := F) i hi 0
  split <;> simp [hδ]

theorem shift_norm (x : Piece F l r) : ‖x * variableX F l r‖ ≤ ‖x‖ := by
  change ‖x.val * X‖ ≤ ‖x.val‖
  simpa using norm_mul_le x.val X

theorem res_X (hl : l ≤ t) (hr : t ≤ r) :
    restrict hl le_rfl hr (variableX F l r) = variableX F t t := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  rw [restrict_entry]
  change Annulus.res hl le_rfl hr (entry n X) = entry n (X : Raw F t t)
  simp [entry_X]

theorem shift_fixed (x : Piece F t t) (hx : x ∈ fixed F t) :
    x * variableX F t t ∈ fixed F t := by
  intro i hi n
  change rootOp t i (entry n (x.val * X)) = 0
  cases n with
  | zero => rw [entry_zero_mul_X, map_zero]
  | succ n => rw [entry_mul_X, hx i hi]

theorem sides_bound (y w : Sides F l t r) {M : ℝ} (h : ‖y‖ ≤ M) (k : ‖w‖ ≤ M) :
    ‖y + w‖ ≤ M := by
  rw [Prod.norm_def] at h k ⊢
  exact max_le ((norm_add_le_max y.1 w.1).trans (max_le (max_le_iff.mp h).1 (max_le_iff.mp k).1))
    ((norm_add_le_max y.2 w.2).trans (max_le (max_le_iff.mp h).2 (max_le_iff.mp k).2))

def allowed (hl : l ≤ t) (hr : t ≤ r) (M : ℝ) (hM : 0 ≤ M) : AddSubgroup (Raw F t t) where
  carrier := {x | ∃ y : Sides F l t r,
    difference hl hr y ∈ fixed F t ∧ ‖y‖ ≤ M ∧ Δ hl hr y = x}
  zero_mem' := ⟨0, by rw [map_zero]; exact (fixed F t).zero_mem, by simpa, map_zero _⟩
  add_mem' := by
    rintro x z ⟨y, hy, hn, rfl⟩ ⟨w, hw, hm, rfl⟩
    exact ⟨y + w, by rw [map_add]; exact (fixed F t).add_mem hy hw,
      sides_bound y w hn hm, map_add ..⟩
  neg_mem' := by
    rintro x ⟨y, hy, hn, rfl⟩
    exact ⟨-y, by rw [map_neg]; exact (fixed F t).neg_mem hy, by simpa, map_neg ..⟩

theorem shift_allowed (hl : l ≤ t) (hr : t ≤ r) (M : ℝ) (hM : 0 ≤ M) :
    ∀ x ∈ allowed (F := F) hl hr M hM, x * X ∈ allowed hl hr M hM := by
  rintro x ⟨⟨u, v⟩, h, hn, rfl⟩
  have he : difference hl hr (u * variableX F l t, v * variableX F t r) =
      difference hl hr (u, v) * variableX F t t := by
    change restrict hl le_rfl le_rfl (u * _) - restrict le_rfl le_rfl hr (v * _) =
      (restrict hl le_rfl le_rfl u - restrict le_rfl le_rfl hr v) * _
    rw [map_mul, map_mul, res_X, res_X, sub_mul]
  exact ⟨(u * variableX F l t, v * variableX F t r), he.symm ▸ shift_fixed _ h,
    (max_le_max (shift_norm u) (shift_norm v)).trans hn,
    congrArg Subtype.val he⟩

variable (S : Shifts t) [CharP F 2] [PerfectRing F 2]

theorem approx_fixed (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (x : Piece F t t) (hx : x ∈ fixed F t) : Approx S hl hr ‖x‖ x.val := by
  have hM := mul_nonneg S.bound_pos.le (norm_nonneg x)
  have step (z : Fibre F t) (hz : z ∈ terms F t) (hn : ‖z‖ ≤ ‖x‖) :
      ∃ y ∈ allowed hl hr _ hM, ‖C z - y‖ ≤ rate S F * ‖x‖ := by
    obtain ⟨v, hv, hv', he⟩ := lift_term S ha hl hr hb z hz
    exact ⟨_, ⟨v, hv, hv'.trans (mul_le_mul_of_nonneg_left hn S.bound_pos.le), rfl⟩,
      he.trans (mul_le_mul_of_nonneg_left hn (rate_pos S F).le)⟩
  obtain ⟨_, ⟨y, hy, hn, rfl⟩, he⟩ := full_step S _ x hx step (shift_allowed hl hr _ hM)
  exact ⟨y, hy, hn, he⟩

include S in
theorem onto_fixed (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (x : Piece F t t) (hx : x ∈ fixed F t) : x ∈ (difference hl hr).range := by
  let d := difference (F := F) hl hr
  let E := (fixed F t).comap d
  have hc : IsClosed (E : Set (Sides F l t r)) :=
    (fixed_closed F t).preimage (difference_cont hl hr)
  let _ : CompleteSpace E := hc.completeSpace_coe
  let L : E →+ fixed F t := (d.comp E.subtype).codRestrict (fixed F t) (fun x ↦ x.property)
  have hL : Continuous L :=
    ((difference_cont hl hr).comp continuous_subtypeVal).subtype_mk _
  have hs : Function.Surjective L := by
    apply Patching.onto_of_approx L hL S.bound_pos.le (rate_pos S F).le (rate_lt S F)
    intro z
    obtain ⟨y, hy, hn, he⟩ := approx_fixed S ha hl hr hb z.val z.property
    exact ⟨⟨y, hy⟩, hn, he⟩
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  exact ⟨y.val, congrArg Subtype.val hy⟩

end ScottishThirty.Deformation.Range.PairedLift
end
