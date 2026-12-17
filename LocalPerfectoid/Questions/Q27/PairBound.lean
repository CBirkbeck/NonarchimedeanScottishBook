module

public import LocalPerfectoid.Questions.Q27.Pair

/-! # Two bounded functions and an obstruction on the intersecting discs -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Pair
open IsUltrametricDist MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d : K) [hd : Fact (0 < ‖d‖ ∧ ‖d‖ < 1)]

def diag : D K →ₐ[K] A d where
  toFun f := ⟨(f, f), (mem d _).mpr ⟨rfl, rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def Y : A d := diag d (T K)

def sep : D K := T K * (T K - algebraMap K (D K) d)

theorem sep_mem : sep d ∈ J d := by
  rw [J, Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker, sep, map_mul, ev_T, zero_mul,
    map_mul, map_sub, ev_T, ev_C, sub_self, mul_zero]
  exact ⟨rfl, rfl⟩

omit [CompleteSpace K] in
theorem sep_ne_zero : sep d ≠ 0 := by
  have ht : T K ≠ 0 := norm_pos_iff.mp ((norm_T K).symm ▸ one_pos)
  refine mul_ne_zero ht (sub_ne_zero.mpr fun h ↦ ?_)
  have he := congrArg norm h
  rw [norm_T, norm_algebraMap'] at he
  exact hd.out.2.ne he.symm

def Z : A d := ⟨(sep d, 0), (ScottishTwenty.Ordinary.Double.mem K _).mpr (by
  change sep d - 0 ∈ J d
  rw [sub_zero]
  exact sep_mem d)⟩

theorem norm_Y : ‖Y d‖ ≤ 1 := by
  change max ‖T K‖ ‖T K‖ ≤ 1
  rw [norm_T, max_self]

omit [CompleteSpace K] in
private theorem norm_diff (x y : D K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [norm_neg, sub_eq_add_neg] using norm_add_le_max x (-y)

theorem norm_Z : ‖Z d‖ ≤ 1 := by
  change max ‖sep d‖ ‖(0 : D K)‖ ≤ 1
  rw [sep, norm_mul, norm_T, one_mul, norm_zero]
  refine max_le ((norm_diff _ _).trans ?_) zero_le_one
  rw [norm_T, norm_algebraMap']
  exact max_le le_rfl hd.out.2.le

theorem relation : Z d ^ 2 = Y d * (Y d - algebraMap K (A d) d) * Z d := by
  rw [sq]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (0 : D K) * 0 = _ * 0
  rw [mul_zero, mul_zero]

/-- The Lipschitz estimate compares the evaluations at the two marked
points and loses exactly one power of their separation. -/
theorem obstruction (t : K) (ht : ‖d‖ < ‖t‖) (w : A d) :
    ¬ ‖Y d * w - t • Z d‖ ≤ ‖d‖ := by
  intro hw
  let c := algebraMap K (D K) t
  let f := w.val.1 - c * (T K - algebraMap K (D K) d) - w.val.2
  rw [norm_def] at hw
  change max ‖T K * w.val.1 - t • sep d‖ ‖T K * w.val.2 - t • (0 : D K)‖ ≤ ‖d‖ at hw
  rw [smul_zero, sub_zero, norm_mul, norm_T, one_mul, Algebra.smul_def, sep,
    mul_left_comm _ (T K), ← mul_sub, norm_mul, norm_T, one_mul] at hw
  have hf : ‖f‖ ≤ ‖d‖ := (norm_diff _ _).trans hw
  have h₀ : ‖(0 : K)‖ ≤ 1 := by simp
  have e := (mem d _).mp w.property
  have h₁ : ev d hd.out.2.le f = 0 := by
    dsimp only [f, c]
    rw [map_sub, map_sub, map_mul, map_sub, ev_T, ev_C, ev_C, sub_self, mul_zero, sub_zero, e.2,
      sub_self]
  have h₂ : ev 0 h₀ f = t * d := by
    dsimp only [f, c]
    rw [map_sub, map_sub, map_mul, map_sub, ev_T, ev_C, ev_C, zero_sub, mul_neg, sub_neg_eq_add,
      e.1, add_sub_cancel_left]
  have hl : ‖ev d hd.out.2.le f - ev 0 h₀ f‖ ≤ ‖d‖ * ‖f‖ :=
    norm_restrictedEval₂_sub_le (RingHom.id K) (fun _ ↦ le_rfl) _ _ (norm_nonneg d)
      (fun _ ↦ by rw [sub_zero, mul_one]) f
  rw [h₁, h₂, zero_sub, norm_neg, norm_mul, mul_comm ‖t‖] at hl
  exact ht.not_ge ((le_of_mul_le_mul_left hl hd.out.1).trans hf)

end ScottishTwentySeven.Pair
end
