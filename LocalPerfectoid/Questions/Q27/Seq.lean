module

public import LocalPerfectoid.Questions.Q20.BoundaryMap
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
public import LocalPerfectoid.Questions.Q09.SplitAscent
public import Mathlib.Analysis.Normed.Algebra.Basic

/-! # Sequences of Banach algebra elements converging to a scalar -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open ScottishTwenty.Shell Filter Topology IsUltrametricDist TauCeti TauCeti.Huber

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)]

theorem ones : ∀ i, ‖(1 : E i)‖ ≤ 1 := fun _ ↦ norm_one.le

/-- The bounded family of images of one scalar. -/
def diag : K →+* Box E (ones E) where
  toFun c := Box.ofFn (ones E) (fun i ↦ algebraMap K (E i) c)
    (r := ‖c‖) fun i ↦ (norm_algebraMap' (E i) c).le
  map_zero' := Box.ext fun i ↦ by simp
  map_one' := Box.ext fun i ↦ by simp
  map_add' _ _ := Box.ext fun i ↦ by simp
  map_mul' _ _ := Box.ext fun i ↦ by simp

@[simp] theorem eval_diag (c : K) (i : ℕ) :
    Box.eval i (diag K E c) = algebraMap K (E i) c := rfl

theorem diag_le (c : K) : ‖diag K E c‖ ≤ ‖c‖ :=
  Box.norm_le fun i ↦ (norm_algebraMap' (E i) c).le

/-- The scalar specifies the value at infinity. -/
def seq : Subring (Box E (ones E) × K) where
  carrier := {x | Corona.red x.1 = Corona.red (diag K E x.2)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by rintro _ _ hx hy; simp only [Set.mem_ofPred_eq] at *; simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]
  mul_mem' := by rintro _ _ hx hy; simp only [Set.mem_ofPred_eq] at *; simp only [Prod.fst_mul,Prod.snd_mul,map_mul,hx,hy]
  neg_mem' := by rintro _ hx; simp only [Set.mem_ofPred_eq] at *; simp only [Prod.fst_neg,Prod.snd_neg,map_neg,hx]

abbrev Seq := ↥(seq K E)

def eval (i : ℕ) : Seq K E →+* E i :=
  (Box.eval i).comp ((RingHom.fst _ _).comp (seq K E).subtype)

def lim : Seq K E →+* K := (RingHom.snd _ _).comp (seq K E).subtype

theorem eval_le (i : ℕ) (x : Seq K E) : ‖eval K E i x‖ ≤ ‖x‖ :=
  (Box.eval_le x.val.1 i).trans (norm_fst_le x.val)

theorem lim_le (x : Seq K E) : ‖lim K E x‖ ≤ ‖x‖ := norm_snd_le x.val

theorem norm_le {x : Seq K E} {r : ℝ} (h : ∀ i, ‖eval K E i x‖ ≤ r)
    (h' : ‖lim K E x‖ ≤ r) : ‖x‖ ≤ r := max_le (Box.norm_le h) h'

theorem eval_continuous (i : ℕ) : Continuous (eval K E i) :=
  (LipschitzWith.mk_one fun (x y : Seq K E) ↦ by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]; exact eval_le K E _ _).continuous

theorem lim_continuous : Continuous (lim K E) :=
  (LipschitzWith.mk_one fun (x y : Seq K E) ↦ by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]; exact lim_le K E _).continuous

theorem converges (x : Seq K E) :
    Tendsto (fun i ↦ ‖eval K E i x - algebraMap K (E i) (lim K E x)‖) atTop (𝓝 0) :=
  Corona.red_eq.mp x.property

@[ext] theorem ext {x y : Seq K E}
    (h : ∀ i, eval K E i x = eval K E i y) (h' : lim K E x = lim K E y) : x = y :=
  Subtype.ext (Prod.ext (Box.ext h) h')

def constants : K →+* Seq K E where
  toFun c := ⟨(diag K E c,c),rfl⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)

@[simp] theorem eval_constants (i : ℕ) (c : K) :
    eval K E i (constants K E c) = algebraMap K (E i) c := rfl

@[simp] theorem lim_constants (c : K) : lim K E (constants K E c) = c := rfl

@[simp] theorem norm_constants (c : K) : ‖constants K E c‖ = ‖c‖ :=
  max_eq_right (diag_le K E c)

theorem constants_continuous : Continuous (constants K E) :=
  (LipschitzWith.mk_one fun (x y : K) ↦ by
    rw [dist_eq_norm,dist_eq_norm,←map_sub,norm_constants]).continuous

instance : NormOneClass (Seq K E) where
  norm_one := by rw [← map_one (constants K E),norm_constants,norm_one]

theorem powMul (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) : IsPowMul (‖·‖ : Seq K E → ℝ) := by
  intro x n hn
  change max ‖x.val.1 ^ n‖ ‖x.val.2 ^ n‖ = (max ‖x.val.1‖ ‖x.val.2‖) ^ n
  rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  exact congrArg₂ max (Box.pow_norm (fun i y _ h ↦ hp i y (Nat.one_le_iff_ne_zero.mpr h)) _ n (by omega)) (norm_pow _ _)

variable [∀ i, IsUltrametricDist (E i)]

instance [∀ i, CompleteSpace (E i)] [CompleteSpace K] : CompleteSpace (Seq K E) := by
  have ht : Continuous (diag K E) := (LipschitzWith.mk_one fun (x y : K) ↦ by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]; exact diag_le K E _).continuous
  have h : IsClosed (seq K E : Set (Box E (ones E) × K)) :=
    isClosed_eq ((Corona.red_continuous (ones E)).comp continuous_fst)
      ((Corona.red_continuous (ones E)).comp (ht.comp continuous_snd))
  exact h.completeSpace_coe

instance [IsUltrametricDist K] : IsUltrametricDist (Seq K E) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  exact max_le ((norm_add_le_max x.val.1 y.val.1).trans
    (max_le_max (norm_fst_le x.val) (norm_fst_le y.val)))
    ((norm_add_le_max x.val.2 y.val.2).trans
      (max_le_max (norm_snd_le x.val) (norm_snd_le y.val)))

instance : Algebra K (Seq K E) := (constants K E).toAlgebra

omit [∀ i, IsUltrametricDist (E i)] in
@[simp] theorem algebraMap_eq (c : K) : algebraMap K (Seq K E) c = constants K E c := rfl

instance : NormedAlgebra K (Seq K E) where
  norm_smul_le a x := by
    rw [Algebra.smul_def,algebraMap_eq]
    exact (norm_mul_le _ _).trans_eq (by rw [norm_constants])

instance [IsUltrametricDist K] : IsTateRing (Seq K E) := IsTateRing.of_normedAlgebra K _

theorem uniform [IsUltrametricDist K] (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) :
    IsUniform (Seq K E) := by
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := Seq K E)
  exact IsUniform.of_isPowMul hw (powMul K E hp)

end ScottishTwentySeven
