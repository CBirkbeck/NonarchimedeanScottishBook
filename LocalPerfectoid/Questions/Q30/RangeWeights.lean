module

public import LocalPerfectoid.Questions.Q30.Paired
public import LocalPerfectoid.Questions.Q30.Squares
public import LocalPerfectoid.Questions.Q30.Local

/-!
# Derivatives of the uniform graph on a subinterval

Each operator on a Gauss fibre is defined by a bounded coefficient
derivation. The table for an even index is defined by the same Laurent
polynomials on each interval. It is bounded up to its threshold.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Correction UniformSpace
variable {F : Type} [Field F] {l r t : ℝ}

def weights (l r : ℝ) (i : ℕ) (j : Var) : SectionRing F l r :=
  if j.1 = 2 * i then value (unit (1, 0)) (unit (0, 1))
    (c l r ∘ symbol (2 * i)) (Paired.table (s i) j.2) else 0

def diff (l r : ℝ) (i : ℕ) : Residue F →+ SectionRing F l r :=
  Rational.diff (c l r) (weights l r i)

theorem ev_weights (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (j : Var) :
    ev hl hr (weights (F := F) l r i j) = weights t t i j := by
  unfold weights
  split
  · have hp (d m : ℤ) : ev hl hr (power (unit (1, 0)) (unit (0, 1)) d m : SectionRing F l r) =
        power (unit (1, 0)) (unit (0, 1)) d m := by rw [power_eq, power_eq, ev_term]
    rw [map_value _ _ _ _ _ _ hp]
    have h : ev hl hr ∘ (c l r ∘ symbol (F := F) (2 * i)) = c t t ∘ symbol (2 * i) :=
      funext fun _ ↦ ev_c hl hr _
    rw [h]
  exact map_zero _

theorem ev_diff (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (z : Residue F) :
    ev hl hr (diff l r i z) = diff t t i z :=
  map_diff (σ := Var) (F := F) (c l r) (c t t) (weights l r i) (weights t t i)
    (ev hl hr) (ev_c hl hr) (ev_weights hl hr i) z

theorem diff_le {i : ℕ} (hi : t ≤ s i) (z : Residue F) : ‖diff t t i z‖ ≤ 1 := by
  apply diff_bound _ _ (fun _ h ↦ const_norm h)
  intro j
  unfold weights
  split
  · exact inner_bound (fun _ ↦ const_le _) gauss hi _
  simp

theorem diff_interval {i : ℕ} (h : l ≤ r) (hi : r ≤ s i) (z : Residue F) :
    ‖diff l r i z‖ ≤ 1 := by
  rw [endpoints h, ev_diff, ev_diff]
  exact max_le (diff_le (h.trans hi) z) (diff_le hi z)

def δ (i : ℕ) {t : ℝ} (hi : t ≤ s i) : Fibre F t →+ Fibre F t :=
  D (diff t t i) le_rfl le_rfl (diff_le hi)

theorem δ_cont (i : ℕ) (hi : t ≤ s i) : Continuous (δ (F := F) i hi) := D_cont ..

theorem δ_rule (i : ℕ) (hi : t ≤ s i) (x y : Fibre F t) :
    δ i hi (x * y) = x * δ i hi y + y * δ i hi x := by
  rw [δ, D_rule _ _ _ _ (Rational.leibniz _ _), ev_self, ev_self, mul_comm _ y]

theorem δ_const (i : ℕ) (hi : t ≤ s i) (x : Residue F) :
    δ i hi (c _ _ x) = diff t t i x := by
  change D _ _ _ _ (term 0 x) = _
  rw [D_term, term_one, one_mul]

theorem δ_mono (i : ℕ) (hi : t ≤ s i) (e : Exp) :
    δ (F := F) i hi (term e 1) = 0 := by
  have h := δ_rule i hi (1 : Fibre F t) 1
  rw [one_mul, one_mul] at h
  have hz := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [← term_one (l := t) (r := t), δ, D_term, term_one, one_mul] at hz
  rw [δ, D_term, hz, mul_zero]

def diffRoot (t : ℝ) (i : ℕ) : Residue F →+ Fibre F t :=
  Rational.diff (c t t) (dv F t i)

theorem root_bound (t : ℝ) (i : ℕ) (x : Residue F) : ‖diffRoot t i x‖ ≤ 1 :=
  diff_bound _ _ (fun _ h ↦ const_norm h) (dv_bound F t i) x

def rootOp (t : ℝ) (i : ℕ) : Fibre F t →+ Fibre F t :=
  D (diffRoot t i) le_rfl le_rfl (root_bound t i)

theorem rootOp_cont (t : ℝ) (i : ℕ) : Continuous (rootOp (F := F) t i) := D_cont ..

theorem rootOp_rule (t : ℝ) (i : ℕ) (x y : Fibre F t) :
    rootOp t i (x * y) = x * rootOp t i y + y * rootOp t i x := by
  rw [rootOp, D_rule _ _ _ _ (Rational.leibniz _ _), ev_self, ev_self, mul_comm _ y]

theorem rootOp_const (t : ℝ) (i : ℕ) (x : Residue F) :
    rootOp t i (c _ _ x) = diffRoot t i x := by
  change D _ _ _ _ (term 0 x) = _
  rw [D_term, term_one, one_mul]

theorem rootOp_mono (t : ℝ) (i : ℕ) (e : Exp) :
    rootOp (F := F) t i (term e 1) = 0 := by
  have h := rootOp_rule t i (1 : Fibre F t) 1
  simp only [one_mul] at h
  have hz := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [← term_one (l := t) (r := t), rootOp, D_term, term_one, one_mul] at hz
  rw [rootOp, D_term, hz, mul_zero]

theorem op_ev (d : Residue F →+ Fibre F t) (hd : ∀ z, ‖d z‖ ≤ 1)
    (hl : l ≤ t) (hr : t ≤ r) (x : SectionRing F l r) :
    D d le_rfl le_rfl hd (ev hl hr x) = D d hl hr hd x := by
  refine Completion.induction_on x (isClosed_eq ((D_cont ..).comp (ev_cont hl hr))
    (D_cont ..)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add, map_add, map_add, map_add, hy, hz]
  | hm j a =>
    change D d _ _ hd (ev hl hr (term j a)) = D d _ _ hd (term j a)
    rw [ev_term, D_term, D_term]

theorem rootOp_ev (hl : a ≤ t) (hr : t ≤ b) (i : ℕ) (x : Base F) :
    rootOp t i (ev hl hr x) = ev hl hr (rootPartial i x) := by
  rw [ev_rootPartial]
  exact op_ev (diffRoot t i) (root_bound t i) hl hr x

theorem δ_threshold (i : ℕ) (x : Base F) :
    δ i le_rfl (restrictS i x) = act Paired.weights Paired.weights_le i x :=
  op_ev (diff (s i) (s i) i) (diff_le le_rfl) _ _ x

end ScottishThirty.Deformation.Range
end
