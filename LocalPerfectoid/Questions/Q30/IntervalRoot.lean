module

public import LocalPerfectoid.Questions.Q30.FreeRoot
public import LocalPerfectoid.Questions.Q30.RangeCut

/-!
# Free-coordinate derivations on closed subintervals

Root differentiation on coefficients is contractive on the whole
interval. Evaluation at each Gauss radius intertwines it with the
corresponding fibre derivative. Thus the disc shift preserves all
fibre equations, including those at a threshold inside the interval.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc UniformSpace Filter Topology
variable {F : Type} [Field F] {l r t : ℝ}

def intervalWeight (l r : ℝ) (i : ℕ) (v : Var) : SectionRing F l r :=
  open scoped Classical in if v = root i then 1 else 0

def intervalDiff (l r : ℝ) (i : ℕ) : Residue F →+ SectionRing F l r :=
  Rational.diff (c l r) (intervalWeight l r i)

theorem intervalDiff_le (l r : ℝ) (i : ℕ) (x : Residue F) :
    ‖intervalDiff l r i x‖ ≤ 1 := by
  apply diff_bound _ _ (fun _ h ↦ const_norm h)
  intro v
  unfold intervalWeight
  split <;> simp

theorem ev_intervalDiff (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (x : Residue F) :
    ev hl hr (intervalDiff l r i x) = diffRoot t i x := by
  refine map_diff (F := F) (c l r) (c t t) (intervalWeight l r i) (dv F t i) (ev hl hr)
    (ev_c hl hr) ?_ x
  intro v
  simp only [intervalWeight,dv]
  split <;> simp

theorem intervalDiff_cont (h : l ≤ r) (i : ℕ) :
    Continuous (dPoly (intervalDiff l r i) : Poly (Residue F) l r →+ SectionRing F l r) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact dPoly_interval _ le_rfl h le_rfl (intervalDiff_le l r i) x

def intervalPartial (h : l ≤ r) (i : ℕ) : SectionRing F l r →+ SectionRing F l r :=
  (dPoly (intervalDiff l r i)).extension (intervalDiff_cont h i)

theorem intervalPartial_cont (h : l ≤ r) (i : ℕ) :
    Continuous (intervalPartial (F := F) h i) := AddMonoidHom.continuous_extension _ _

theorem ev_intervalPartial (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (x : SectionRing F l r) :
    ev hl hr (intervalPartial (hl.trans hr) i x) = rootOp t i (ev hl hr x) := by
  rw [rootOp,op_ev]
  refine Completion.induction_on x (isClosed_eq
    ((ev_cont hl hr).comp (intervalPartial_cont _ _)) (D_cont ..)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add,map_add,map_add,map_add,hy,hz]
  | hm j a =>
    change ev hl hr (intervalPartial (hl.trans hr) i (term j a)) =
      D (diffRoot t i) hl hr (root_bound t i) (term j a)
    have e : intervalPartial (hl.trans hr) i (term j a) = term j 1 * intervalDiff l r i a :=
      (AddMonoidHom.extension_coe _ (intervalDiff_cont (hl.trans hr) i) _).trans
        (dPoly_mono (intervalDiff l r i) j a)
    rw [e,map_mul,ev_term,ev_intervalDiff,D_term]

theorem intervalPartial_bound (h : l ≤ r) (i : ℕ) (x : SectionRing F l r) :
    ‖intervalPartial h i x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (intervalPartial_cont h i).norm
    continuous_norm) ?_
  intro y
  rw [intervalPartial,AddMonoidHom.extension_coe,Completion.norm_coe]
  exact dPoly_interval _ le_rfl h le_rfl (intervalDiff_le l r i) y

def intervalShift (h : l ≤ r) (i : ℕ) (x : Raw F l r) : Raw F l r :=
  Patching.Restricted.ofCoeff (fun μ ↦ intervalPartial h i (entry (μ 0 + 1) x)) (by
    have e : Function.Injective (fun μ : Fin 1 →₀ ℕ ↦ μ 0) :=
      (Finsupp.uniqueEquiv (0 : Fin 1)).injective
    have ht := (entry_null x).comp (tendsto_add_atTop_nat 1)
    rw [← Nat.cofinite_eq_atTop] at ht
    have h := ((intervalPartial_cont h i).tendsto 0).comp (ht.comp e.tendsto_cofinite)
    rw [map_zero] at h
    exact h)

theorem entry_intervalShift (h : l ≤ r) (i : ℕ) (x : Raw F l r) (n : ℕ) :
    entry n (intervalShift h i x) = intervalPartial h i (entry (n+1) x) := by
  change intervalPartial h i (entry ((Finsupp.single (0 : Fin 1) n) 0 + 1) x) = _
  rw [Finsupp.single_eq_same]

theorem intervalShift_mem (h : l ≤ r) (i : ℕ) (x : Piece F l r) :
    intervalShift h i x.val ∈ chart F l r := by
  intro t hl hr
  have e : atRadius hl hr (intervalShift h i x.val) =
      fun n ↦ rootOp t i (atRadius hl hr x.val (n+1)) := by
    funext n
    rw [atRadius,entry_intervalShift,ev_intervalPartial hl hr,atRadius]
  rw [e]
  exact (x.property t hl hr).shift i

def intervalRoot (h : l ≤ r) (i : ℕ) : Piece F l r →+ Piece F l r where
  toFun x := ⟨intervalShift h i x.val,intervalShift_mem h i x⟩
  map_zero' := by
    apply Subtype.ext
    change intervalShift h i (0 : Raw F l r) = 0
    apply Disc.ext
    intro n
    simp [entry_intervalShift]
  map_add' x y := by
    apply Subtype.ext
    change intervalShift h i (x.val + y.val) = intervalShift h i x.val + intervalShift h i y.val
    apply Disc.ext
    intro n
    simp only [entry_intervalShift,map_add]

theorem intervalRoot_entry (h : l ≤ r) (i : ℕ) (x : Piece F l r) (n : ℕ) :
    entry n (intervalRoot h i x).val = intervalPartial h i (entry (n+1) x.val) :=
  entry_intervalShift h i x.val n

theorem intervalRoot_bound (h : l ≤ r) (i : ℕ) (x : Piece F l r) : ‖intervalRoot h i x‖ ≤ ‖x‖ := by
  change ‖(intervalRoot h i x).val‖ ≤ ‖x.val‖
  apply Disc.norm_le
  intro n
  rw [intervalRoot_entry]
  exact (intervalPartial_bound h i _).trans (entry_bound _ _)

theorem intervalRoot_cont (h : l ≤ r) (i : ℕ) : Continuous (intervalRoot (F := F) h i) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact intervalRoot_bound h i x

theorem restrict_root (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (x : Piece F l r) :
    restrict hl le_rfl hr (intervalRoot (hl.trans hr) i x) =
      freeRoot t i (restrict hl le_rfl hr x) := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  have e (y : SectionRing F l r) : Annulus.res hl le_rfl hr y = ev hl hr y :=
    (ev_self _).symm.trans (ev_res hl le_rfl hr le_rfl le_rfl y)
  rw [freeRoot_entry,restrict_entry,restrict_entry,intervalRoot_entry,e,e,ev_intervalPartial]

end ScottishThirty.Deformation.Range
end
