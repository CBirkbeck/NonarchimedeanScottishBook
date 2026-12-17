module
public import LocalPerfectoid.Questions.Q30.UniformWitness

/-!
# The actual stalk of the uniform deformation

The witness sequences in X have degree one. Their consecutive differences
have degree zero, so division by the cut monomial is controlled in the
ambient uniform norm without a bound on horizontal elements in general.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii Disc TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Filter Topology

variable {F : Type} [Field F]
local instance fieldOuter : NontriviallyNormedField (Fibre F b) := field irrational_b

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)
    (hi : Initial w) (hv : ∀ i j, w i (root j) = 0)

include hi hv in
theorem sectionZ_mem (i n : ℕ) : sectionZ i n ∈ horizontal w hw := by
  intro j
  dsimp only [condition,Along]
  refine ⟨?_,?_,?_⟩
  · rw [zeroZ,partialB,partial_Z]
  · rw [zeroZ,partialS,partial_Z]
  intro m
  cases m with
  | zero =>
    rw [succZ,ite_eq_left rfl,zeroZ,partialS,partial_V]
    exact (act_Z w hw hi i j n).symm
  | succ k =>
    rw [succZ,succZ,ite_eq_right (Nat.succ_ne_zero k),map_zero]
    split
    · rw [act,derive_V,hv,mul_zero]
    rw [map_zero,mul_zero]

def witness (hi : Initial w) (hv : ∀ i j, w i (root j) = 0) (i n : ℕ) : Ring w hw :=
  ⟨sectionZ i n, sectionZ_mem w hw hi hv i n⟩

theorem tangent_witness (i j n : ℕ) :
    tangent w hw j (witness w hw hi hv i n) = if i = j then 1 else 0 := by
  change partialB j (entry (0+1) (sectionZ i n)) = _
  rw [succZ,ite_eq_left rfl,partialB,partial_V]

include hi hv in
theorem smallCoeff_mem (i n : ℕ) : C (smallCoeff i n) ∈ horizontal w hw := by
  have h := (horizontal w hw).mul_mem
    ((horizontal w hw).sub_mem (sectionZ_mem w hw hi hv i (n+1))
      (sectionZ_mem w hw hi hv i n)) ((constant w hw (-(outer i))) ^ n).property
  change (sectionZ i (n+1) - sectionZ i n) * C (term (-(outer i)) 1) ^ n ∈ horizontal w hw at h
  rw [difference_Z,mul_assoc,← mul_pow,← map_mul,U,term_mul,add_neg_cancel,
    one_mul,term_one,map_one,one_pow,mul_one] at h
  exact h

def errorTerm (hi : Initial w) (hv : ∀ i j, w i (root j) = 0) (i n : ℕ) : Ring w hw :=
  ⟨C (smallCoeff i n), smallCoeff_mem w hw hi hv i n⟩

theorem error_null (i : ℕ) : Tendsto (errorTerm w hw hi hv i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun n ↦ ‖C (smallCoeff (F := F) i n)‖) atTop (𝓝 0)
  simp only [norm_C]
  exact tendsto_zero_iff_norm_tendsto_zero.mp (smallCoeff_null i)

def boundaryPoint : spa (powerBoundedSubring (Ring w hw)) :=
  point (fun _ hx ↦ mem_powerBoundedSubring.mp hx) (evaluate w hw) (evaluate_cont w hw)

theorem boundary_rank : Nonempty (boundaryPoint w hw).val.valuation.RankOne :=
  norm_point_rank_one (Bp := powerBoundedSubring (Ring w hw))
    (fun _ hx ↦ mem_powerBoundedSubring.mp hx) (evaluate w hw) (evaluate_cont w hw)

include hi hv in
theorem stalk (P : PairOfDefinition (Ring w hw)) {Ap : Subring (Ring w hw)}
    (hAp : ∀ ⦃x⦄, x ∈ Ap → IsPowerBounded x) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp (evaluate w hw) (evaluate_cont w hw))) := by
  refine nonnoetherian_stalk_of_derivations P hAp (evaluate w hw) (evaluate_cont w hw)
    (tangent w hw) (tangent_cont w hw) (tangent_rule w hw)
    (fun i ↦ constant w hw (outer i)) ?_
    (witness w hw hi hv) (errorTerm w hw hi hv) (error_null w hw hi hv) ?_ ?_ ?_ ?_
  · intro i
    change ‖restrictB (entry 0 (C (term (outer i) 1 : Base F)))‖ ≤ 1
    rw [entry_C,ite_eq_left rfl]
    exact disc i
  · intro i n
    apply Subtype.ext
    exact difference_Z i n
  · intro i
    change Tendsto (fun n ↦ restrictB (entry 0 (sectionZ (F := F) i n))) atTop (𝓝 0)
    simp only [zeroZ]
    exact Z_limit i
  · intro i n
    rw [tangent_witness,ite_eq_left rfl]
  · intro i j hij n
    rw [tangent_witness,ite_eq_right hij.ne]

end ScottishThirty.Deformation
end
