module

public import LocalPerfectoid.Questions.Q27.Seq

/-! # Isometric inclusion of one coordinate as an idempotent summand -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open ScottishTwenty.Shell Filter Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)]

def single (i : ℕ) (a : E i) : Seq K E :=
  let v : Box E (ones E) := Box.ofFn (ones E) (Pi.single i a) (r := ‖a‖) fun j ↦ by
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  ⟨(v,0),by
    apply Corona.red_eq.mpr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hj
    simp [v,Pi.single_eq_of_ne hj.ne']⟩

@[simp] theorem eval_single (i : ℕ) (a : E i) :
    eval K E i (single K E i a) = a := Pi.single_eq_same _ _

@[simp] theorem eval_single_ne (i j : ℕ) (h : i ≠ j) (a : E j) :
    eval K E i (single K E j a) = 0 := Pi.single_eq_of_ne h _

@[simp] theorem lim_single (i : ℕ) (a : E i) : lim K E (single K E i a) = 0 := rfl

@[simp] theorem norm_single (i : ℕ) (a : E i) : ‖single K E i a‖ = ‖a‖ := by
  refine le_antisymm (norm_le K E (fun j ↦ ?_) (by simp)) ?_
  · by_cases h : j = i
    · subst j; simp
    · simp [h]
  · simpa using eval_le K E i (single K E i a)

def singleAdd (i : ℕ) : E i →+ Seq K E where
  toFun := single K E i
  map_zero' := by
    apply ext K E _ (by simp)
    intro j
    rcases eq_or_ne j i with rfl|h <;> simp_all
  map_add' _ _ := by
    apply ext K E _ (by simp)
    intro j
    rcases eq_or_ne j i with rfl|h <;> simp_all

theorem single_continuous (i : ℕ) : Continuous (single K E i) := by
  change Continuous (singleAdd K E i)
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.mk_one fun (x y : E i) ↦ ?_
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact (norm_single K E i (x-y)).le

theorem single_mul (i : ℕ) (x : Seq K E) (a : E i) :
    single K E i (eval K E i x * a) = x * single K E i a := by
  apply ext K E _ (by simp)
  intro j
  rcases eq_or_ne j i with rfl|h <;> simp_all

end ScottishTwentySeven
