module
public import LocalPerfectoid.Questions.Q30.Along
public import LocalPerfectoid.Questions.Q30.Disc
public import LocalPerfectoid.Questions.Q30.UniformWeights

/-!
# A closed uniform graph in one ordinary annulus with a disc variable

The equations are imposed on the formal coefficients in X at each
threshold. We record the degree-zero equation also at the endpoint for
evaluating the derivations on germs.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii Disc TauCeti TauCeti.Huber
variable {F : Type} [Field F]

abbrev ambient (F : Type) [Field F] := Series (Base F)

def partialS (i : ℕ) : Base F →+ Fibre F (s i) :=
  derive (a_lt_s i).le (s_lt_b i).le (dv F (s i) i) (dv_bound F (s i) i)

def partialB (i : ℕ) : Base F →+ Fibre F b :=
  derive a_le_b le_rfl (dv F b i) (dv_bound F b i)

abbrev restrictS (i : ℕ) : Base F →+* Fibre F (s i) :=
  ev (a_lt_s i).le (s_lt_b i).le

abbrev restrictB : Base F →+* Fibre F b := ev a_le_b le_rfl

theorem entry_cont (n : ℕ) : Continuous (entry (R := Base F) n) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x ↦ by rw [one_mul]; exact entry_bound n x)

theorem entry_one_mul (x y : ambient F) :
    entry 1 (x*y) = entry 0 x * entry 1 y + entry 1 x * entry 0 y := by
  have h : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by
    ext ⟨u,v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [entry_mul,h]
  simp

theorem partialB_rule (i : ℕ) (x y : Base F) :
    partialB i (x*y) = restrictB x * partialB i y + partialB i x * restrictB y :=
  derive_rule ..

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

def condition (i : ℕ) (x : ambient F) : Prop :=
  partialB i (entry 0 x) = 0 ∧
  Along (partialS i) (act w hw i) (restrictS i π) (fun n ↦ entry n x)

theorem condition_mul (i : ℕ) (x y : ambient F)
    (hx : condition w hw i x) (hy : condition w hw i y) : condition w hw i (x*y) := by
  constructor
  · rw [entry_zero_mul, partialB_rule, hx.1,hy.1,mul_zero,zero_mul,zero_add]
  exact along_mul (restrictS i) (partialS i) (act w hw i)
    (derive_rule _ _ _ _) (derive_rule _ _ _ _) (restrictS i π)
    (fun n ↦ entry n x) (fun n ↦ entry n y) _ (fun n ↦ entry_mul n x y) hx.2 hy.2

theorem condition_term (i : ℕ) (e : Exp) : condition w hw i (C (term e 1)) := by
  simp only [condition,Along,entry_C,partialB,partialS,act]
  refine ⟨by rw [ite_true,derive_term],by rw [ite_true,derive_term],?_⟩
  intro n
  rw [ite_eq_right (Nat.succ_ne_zero n),map_zero]
  split <;> simp only [derive_term,map_zero,mul_zero]

def horizontal : Subring (ambient F) where
  carrier := {x | ∀ i, condition w hw i x}
  zero_mem' i := by simp [condition,Along]
  one_mem' i := by simpa only [term_one,map_one] using condition_term w hw i 0
  neg_mem' := fun {x} hx i ↦ by
    obtain ⟨h,k,h'⟩ := hx i
    simp only [condition,Along,map_neg,h,k,h',neg_zero,mul_neg,and_self,implies_true]
  add_mem' := fun {x y} hx hy i ↦ by
    obtain ⟨h,k,h'⟩ := hx i
    obtain ⟨l,m,l'⟩ := hy i
    simp only [condition,Along,map_add,h,k,h',l,m,l',add_zero,mul_add,and_self,implies_true]
  mul_mem' hx hy i := condition_mul w hw i _ _ (hx i) (hy i)

abbrev Ring := ↥(horizontal w hw)

theorem closed : IsClosed (horizontal w hw : Set (ambient F)) := by
  change IsClosed {x : ambient F | ∀ i, condition w hw i x}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have h₁ : Continuous (partialB (F := F) i) := derive_cont ..
  have h₂ : Continuous (partialS (F := F) i) := derive_cont ..
  have h₃ : Continuous (act w hw i) := derive_cont ..
  simp only [condition,Along,Set.ofPred_and]
  refine (isClosed_eq (h₁.comp (entry_cont 0)) continuous_const).inter
    ((isClosed_eq (h₂.comp (entry_cont 0)) continuous_const).inter ?_)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_eq (h₂.comp (entry_cont (n+1)))
    (continuous_const.mul (h₃.comp (entry_cont n)))

instance : CompleteSpace (Ring w hw) := (closed w hw).completeSpace_coe

def constant (e : Exp) : Ring w hw := ⟨C (term e 1),fun i ↦ condition_term w hw i e⟩

theorem pseudo : IsPseudoUniformizer (constant w hw (1,0)) := by
  refine IsPseudoUniformizer.of_norm_lt_one ?_ ?_
  · apply IsUnit.of_mul_eq_one (constant w hw (-(1,0)))
    apply Subtype.ext
    change C π * C πinv = (1 : ambient F)
    rw [← map_mul,π_inv,map_one]
  change ‖C π‖ < (1 : ℝ)
  rw [norm_C]
  exact pi_small _ _ _

instance : IsTateRing (Ring w hw) := by
  refine IsTateRing.of_isUnit_norm_lt_one (pseudo w hw).isUnit ?_
  change ‖C π‖ < (1 : ℝ)
  rw [norm_C]
  exact pi_small _ _ _

theorem uniform : IsUniform (Ring w hw) := by
  apply IsUniform.of_isPowMul (pseudo w hw)
  intro x n hn
  exact Disc.isPowMul (norm_pow_mul (Residue F) a_le_b) x.val hn

end ScottishThirty.Deformation
end
