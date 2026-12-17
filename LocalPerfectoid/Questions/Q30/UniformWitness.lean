module
public import LocalPerfectoid.Questions.Q30.UniformGraph
public import LocalPerfectoid.Questions.Q30.Analytic

/-!
# Tangent directions in the uniform graph

The coefficient of X, differentiated in vᵢ, is a derivation relative
to the evaluation at the outer radius with X = 0. Consecutive terms of
the witnesses have the same X coefficient. This gives a bound on the
whole disc for their normalized difference.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii Disc TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Filter Topology

variable {F : Type} [Field F]
local instance fieldB : NontriviallyNormedField (Fibre F b) := field irrational_b

def sectionZ (i n : ℕ) : ambient F := C (Z i n) + C (V i) * X

@[simp] theorem zeroZ (i n : ℕ) : entry 0 (sectionZ (F := F) i n) = Z i n := by
  simp [sectionZ]

@[simp] theorem succZ (i n m : ℕ) :
    entry (m+1) (sectionZ (F := F) i n) = if m = 0 then V i else 0 := by
  simp [sectionZ]

theorem W_small (i : ℕ) : ‖restrictB (W (F := F) i)‖ < 1 := by
  rw [W,map_mul]
  have h := norm_mul_le_of_le (ev_le (k := Residue F) a_le_b le_rfl π) (disc (F := F) i)
  rw [mul_one] at h
  exact h.trans_lt (pi_small _ _ _)

theorem Z_limit (i : ℕ) : Tendsto (fun n ↦ restrictB (Z (F := F) i n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) (W_small (F := F) i)).const_mul ‖restrictB (πinv (F := F))‖
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun n ↦ ?_) h
  rw [Z,map_mul,map_mul,map_pow]
  have ht := norm_mul_le_of_le ((ev_le a_le_b le_rfl _).trans (coeff_bound (F := F) i n))
    (norm_pow_le (restrictB (W (F := F) i)) n)
  rw [one_mul] at ht
  exact norm_mul_le_of_le le_rfl ht

def smallCoeff (i n : ℕ) : Base F :=
  π ^ n * (πinv * (coeff i (n+1) * W i - coeff i n))

theorem smallCoeff_null (i : ℕ) : Tendsto (smallCoeff (F := F) i) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (pi_small (Residue F) a b)).mul_const
    (‖πinv (F := F)‖ * (‖W (F := F) i‖ + 1))
  rw [zero_mul] at h
  refine squeeze_zero_norm (fun n ↦ norm_mul_le_of_le (norm_pow_le _ _)
    (norm_mul_le_of_le le_rfl ?_)) h
  apply (norm_sub_le ..).trans
  refine add_le_add ?_ (coeff_bound i n)
  simpa using norm_mul_le_of_le (coeff_bound (F := F) i (n+1)) (le_refl ‖W (F := F) i‖)

theorem difference_Z (i n : ℕ) :
    sectionZ (F := F) i (n+1) - sectionZ i n = C (smallCoeff i n) * C (U i) ^ n := by
  rw [sectionZ,sectionZ,add_sub_add_right_eq_sub,← map_sub,← map_pow,← map_mul]
  apply congrArg C
  rw [Z,Z,smallCoeff,pow_succ',W,mul_pow]
  ring

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

def evaluate : Ring w hw →+* Fibre F b where
  toFun x := restrictB (entry 0 x.val)
  map_zero' := by simp
  map_one' := by
    change restrictB (entry 0 (1 : ambient F)) = 1
    rw [← map_one C, entry_C, ite_eq_left rfl,map_one]
  map_add' x y := by simp
  map_mul' x y := by simp

theorem evaluate_cont : Continuous (evaluate w hw) :=
  (ev_cont a_le_b le_rfl).comp ((entry_cont 0).comp continuous_subtypeVal)

def tangent (i : ℕ) : Ring w hw →+ Fibre F b :=
  (partialB i).comp ((entry 1).comp (horizontal w hw).subtype.toAddMonoidHom)

theorem tangent_cont (i : ℕ) : Continuous (tangent w hw i) :=
  (show Continuous (partialB (F := F) i) from derive_cont ..).comp
    ((entry_cont 1).comp continuous_subtypeVal)

theorem tangent_rule (i : ℕ) (x y : Ring w hw) :
    tangent w hw i (x*y) = evaluate w hw x * tangent w hw i y +
      evaluate w hw y * tangent w hw i x := by
  change partialB i (entry 1 (x.val * y.val)) =
    restrictB (entry 0 x.val) * partialB i (entry 1 y.val) +
    restrictB (entry 0 y.val) * partialB i (entry 1 x.val)
  rw [entry_one_mul,map_add,partialB_rule,partialB_rule,(x.property i).1,(y.property i).1]
  rw [zero_mul,add_zero,mul_zero,zero_add,mul_comm (partialB i (entry 1 x.val))]

theorem domain : IsDomain (Ring w hw) := by
  let : IsDomain (Base F) := Function.Injective.isDomain restrictB (ev_inj a_le_b le_rfl)
  exact Function.Injective.isDomain (horizontal w hw).subtype Subtype.val_injective

end ScottishThirty.Deformation
end
