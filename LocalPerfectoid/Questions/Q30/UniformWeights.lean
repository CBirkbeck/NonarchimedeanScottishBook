module
public import LocalPerfectoid.Questions.Q30.Example
public import LocalPerfectoid.Questions.Q30.OrdNoeth

/-!
# The two coefficient derivatives for the uniform annulus

Even indices carry the old initial symbols. The zeroth symbol at an
odd index is the new square root vᵢ. The calculation works for all
contractive choices of the remaining weights. They affect the
noetherianity argument but do not enter the stalk witnesses.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii Filter Topology

variable {F : Type} [Field F]

abbrev Weights (F : Type) [Field F] := (i : ℕ) → Var → Fibre F (s i)

def root (i : ℕ) : Var := (2*i+1,.initial 0)
def letter (i n : ℕ) : Var := (2*i,.initial n)
def V (i : ℕ) : Base F := term 0 (symbol (root i).1 (root i).2)

open scoped Classical in
def dv (F : Type) [Field F] (t : ℝ) (i : ℕ) (u : Var) : Fibre F t :=
  if u = root i then 1 else 0

theorem dv_bound (F : Type) [Field F] (t : ℝ) (i : ℕ) (u : Var) :
    ‖dv F t i u‖ ≤ 1 := by
  unfold dv
  split <;> simp

section Derivation
variable {t : ℝ} (hl : a ≤ t) (hr : t ≤ b)
  (w : Var → Fibre F t) (hw : ∀ j, ‖w j‖ ≤ 1)

def derive : Base F →+ Fibre F t :=
  D (Rational.diff (σ := Var) (F := F) (c t t) w) hl hr
    (diff_bound (σ := Var) (F := F) (K := Fibre F t) (c t t) w (fun _ h ↦ const_norm h) hw)

theorem derive_cont : Continuous (derive hl hr w hw) := D_cont ..

theorem derive_rule (x y : Base F) :
    derive hl hr w hw (x*y) =
      ev hl hr x * derive hl hr w hw y + derive hl hr w hw x * ev hl hr y :=
  D_rule _ _ _ _ (Rational.leibniz (σ := Var) (F := F) (c t t) w) x y

theorem derive_symbol (e : Exp) (u : Var) :
    derive hl hr w hw (term e (symbol u.1 u.2)) = term e 1 * w u := by
  rw [derive, D_term]
  exact congrArg (term e 1 * ·) (Rational.diff_X (F := F) (c t t) w u)

theorem derive_term (e : Exp) : derive hl hr w hw (term e 1) = 0 := by
  have h := derive_rule hl hr w hw 1 1
  rw [mul_one, map_one (ev hl hr), one_mul, mul_one] at h
  have h1 := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [derive, D_term]
  rw [← term_one (l := a) (r := b), derive, D_term, term_one, one_mul] at h1
  rw [h1,mul_zero]

theorem derive_V (i : ℕ) : derive hl hr w hw (V i) = w (root i) := by
  rw [show V i = (term 0 (symbol (root i).1 (root i).2) : Base F) from rfl,
    derive_symbol hl hr w hw _ (root i), term_one, one_mul]

end Derivation

def π : Base F := term (1,0) 1
def πinv : Base F := term (-(1,0)) 1
def U (i : ℕ) : Base F := term (outer i) 1
def W (i : ℕ) : Base F := π * U i
def coeff (i n : ℕ) : Base F :=
  term (shift i n,0) (symbol (2*i) (.initial (n*N i)))

theorem coeff_bound (i n : ℕ) : ‖coeff (F := F) i n‖ ≤ 1 := by
  unfold coeff
  rw [term_const]
  apply (norm_mul_le_of_le _ (const_le _)).trans (one_mul _).le
  rw [norm_term _ one_ne_zero]
  have h : (0 : ℝ) ≤ shift i n := by exact_mod_cast shift_nonneg i n
  simp [Annulus.W,wt,Real.exp_le_one_iff,h]

def Z (i n : ℕ) : Base F := πinv * (coeff i n * W i ^ n)

theorem π_inv : π * πinv = (1 : Base F) := by
  rw [π,πinv,term_mul,add_neg_cancel,one_mul,term_one]

section
variable {t : ℝ} (hl : a ≤ t) (hr : t ≤ b)
    (w : Var → Fibre F t) (hw : ∀ j, ‖w j‖ ≤ 1)

theorem derive_Z (i n : ℕ) :
    derive hl hr w hw (Z i n) =
      ev hl hr πinv * (term (shift i n,0) 1 * w (letter i (n*N i)) * ev hl hr (W i ^ n)) := by
  have h (m : ℕ) : derive hl hr w hw (W i ^ m) = 0 := by
    induction m with
    | zero => rw [pow_zero,← term_one,derive_term]
    | succ m ih =>
      rw [pow_succ,derive_rule,ih]
      simp only [W,π,U,derive_rule,derive_term,mul_zero,zero_mul,zero_add]
  have e : derive hl hr w hw (coeff i n) = term (shift i n,0) 1 * w (letter i (n*N i)) :=
    derive_symbol hl hr w hw _ (letter i (n*N i))
  rw [Z,derive_rule,derive_rule,e,h]
  simp only [πinv,derive_term,zero_mul,mul_zero,add_zero,zero_add]

theorem partial_Z (i j n : ℕ) :
    derive hl hr (dv F t j) (dv_bound F t j) (Z i n) = 0 := by
  have hn : letter i (n * N i) ≠ root j := by
    intro he
    have := congrArg Prod.fst he
    simp only [letter,root] at this
    omega
  rw [derive_Z]
  simp only [dv, ite_eq_right hn, mul_zero, zero_mul]

theorem partial_V (i j : ℕ) :
    derive hl hr (dv F t j) (dv_bound F t j) (V i) = if i = j then 1 else 0 := by
  rw [derive_V, dv]
  have he : root i = root j ↔ i = j := by
    simp only [root, Prod.mk.injEq, and_true]
    omega
  simp only [he]

end

def Initial (w : Weights F) : Prop :=
  ∀ j i n, w j (letter i n) = if j = i then term (⌈s j * n⌉,n) 1 else 0

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

abbrev act (i : ℕ) :=
  derive (a_lt_s i).le (s_lt_b i).le (w i) (hw i)

theorem act_Z (h : Initial w) (i j n : ℕ) :
    ev (a_lt_s j).le (s_lt_b j).le π * act w hw j (Z i n) =
      if i = j then 1 else 0 := by
  rw [act,derive_Z,← mul_assoc,← map_mul,π_inv,map_one,one_mul,h]
  by_cases e : j = i
  · subst j
    have he : (shift i n, (0 : ℤ)) + (⌈s i * (n * N i : ℕ)⌉, ((n * N i : ℕ) : ℤ)) =
        pos i n := by simp [shift,pos]
    rw [ite_eq_left rfl,ite_eq_left rfl,term_mul,one_mul,he,← ev_term,← map_mul]
    exact (congrArg (ev (a_lt_s i).le (s_lt_b i).le) (inverse_power i n)).trans (map_one _)
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),mul_zero,zero_mul]

end ScottishThirty.Deformation
end
