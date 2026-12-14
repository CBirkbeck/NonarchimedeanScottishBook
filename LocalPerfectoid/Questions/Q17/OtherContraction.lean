module

public import LocalPerfectoid.Shared.OtherSeries
public import LocalPerfectoid.Shared.CompareChar
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing
public import Mathlib.Analysis.Normed.Field.Instances

/-!
# Maximal ideals under rational localization

The chart is the actual completed Huber localization at the fraction 1/t.
Its nontriviality follows by mapping to a completed normed fraction field.
Every nonzero element of the base becomes a unit on this chart. Thus every
maximal ideal contracts to the nonmaximal zero ideal.
-/

@[expose] public section
namespace LocalPerfectoid.Maximal
noncomputable section
open Sparse TauCeti.Huber UniformSpace

variable {Γ C : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Weight Γ] [CommRing C] [IsDomain C]

scoped instance tate : IsTateRing (Series Γ C) := by
  obtain ⟨i,hi⟩ := Weight.pos (Γ := Γ)
  apply IsTateRing.of_isUnit_norm_lt_one (X_unit i)
  rw [norm_X one_ne_zero, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr hi

lemma pmul : IsPowMul (‖·‖ : Series Γ C → ℝ) := fun x {_} _ => norm_pow x _

scoped instance uniform : IsUniform (Series Γ C) := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Series Γ C)
  exact IsUniform.of_isPowMul hπ pmul

scoped instance domain : IsDomain (Series Γ C) := by
  have : NoZeroDivisors (Series Γ C) := by
    constructor
    intro x y h
    have he := congrArg norm h
    rw [norm_mul,norm_zero,mul_eq_zero,norm_eq_zero,norm_eq_zero] at he
    exact he
  have : Nontrivial (Series Γ C) := ⟨1,0, norm_ne_zero_iff.mp (norm_one.trans_ne one_ne_zero)⟩
  exact NoZeroDivisors.to_isDomain _

section Chart
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsDomain A]
    [NormMulClass A] [NormOneClass A] [IsTateRing A]

def chart (t : A) : RationalChart A :=
  ⟨t, {1}, by simp⟩

omit [IsDomain A] [NormMulClass A] [NormOneClass A] [IsTateRing A] in
lemma inverse_pb (t : A) (P : PairOfDefinition A) :
    IsPowerBounded (↑((chart t).isUnit_ι P).unit⁻¹ : (chart t).model P) := by
  simpa only [map_one,one_mul] using
    (chart t).isPowerBounded_fraction P 1 (Finset.mem_singleton_self _)

omit [NormOneClass A] [IsTateRing A] in
lemma chart_nontrivial {t : A} (ht : ‖t‖ = 1) (P : PairOfDefinition A) :
    Nontrivial ((chart t).model P) := by
  let v : AbsoluteValue A ℝ := {
    toFun := norm
    map_mul' := norm_mul
    nonneg' := norm_nonneg
    eq_zero' := fun _ => norm_eq_zero
    add_le' := norm_add_le }
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  let E := FractionRing A
  let u := TauCeti.fractionRingAbsoluteValue E v
  let : NormedField E := u.toNormedField
  have : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (TauCeti.isNonarchimedean_fractionRingAbsoluteValue E v hv)
  have : IsUltrametricDist (Completion E) := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_le <;> fun_prop
    | ih x y =>
      simpa only [← Completion.coe_add, Completion.norm_coe] using
        IsUltrametricDist.norm_add_le_max x y
  let f : A →+* Completion E := Completion.coeRingHom.comp (algebraMap A E)
  have he (x : A) : ‖f x‖ = ‖x‖ :=
    (Completion.norm_coe _).trans (TauCeti.fractionRingAbsoluteValue_algebraMap E v x)
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,← map_sub,he,dist_eq_norm]
  have hu : IsUnit (f (chart t).den) :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((he t).trans ht |>.trans_ne one_ne_zero))
  have hb : ∀ x ∈ (chart t).nums, IsPowerBounded (f x * ↑hu.unit⁻¹) := by
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    rw [map_one,one_mul]
    apply IsPowerBounded.of_norm_le_one
    rw [Units.val_inv_eq_inv_val,IsUnit.unit_spec,norm_inv,he,show (chart t).den = t from rfl,
      ht,inv_one]
  obtain ⟨g,-,-⟩ := (chart t).extend P f hf.continuous hu hb
  exact g.domain_nontrivial

omit [IsDomain A] [NormMulClass A] [NormOneClass A] [IsTateRing A] in
lemma chart_inverts {t x y : A} (P : PairOfDefinition A) {n : ℕ}
    (he : ‖t^n - x*y‖ < 1) : IsUnit ((chart t).ι P x) := by
  let c := chart t
  let f := c.ι P
  let u := ((c.isUnit_ι P).unit⁻¹ : (c.model P)ˣ)
  have hn : IsTopologicallyNilpotent (t^n - x*y) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one he
  have hi : IsPowerBounded (u : c.model P) := inverse_pb t P
  have h := ((hi.pow n).isTopologicallyNilpotent_mul (hn.map (c.continuous_ι P))).isUnit_one_sub
  have hu : (u : c.model P) * f t = 1 := (c.isUnit_ι P).val_inv_mul
  change IsUnit (1 - (u : c.model P)^n * f (t^n - x*y)) at h
  rw [map_sub,mul_sub,map_pow,← mul_pow,hu,one_pow,sub_sub_cancel,map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right h)

/-- A maximal ideal in a completed chart whose contraction is zero and not maximal. -/
def FailedContraction (A : Type) [NormedCommRing A] : Prop :=
  ∃ (c : RationalChart A) (P : PairOfDefinition A) (m : Ideal (c.model P)),
    m.IsMaximal ∧ m.comap (c.ι P) = ⊥ ∧ ¬ (m.comap (c.ι P)).IsMaximal

omit [NormOneClass A] in
lemma fails_of_approx {t : A} (ht : ‖t‖ = 1) (hn : ¬ IsUnit t)
    (ha : ∀ x : A, x ≠ 0 → ∃ (n : ℕ) (y : A), ‖t ^ n - x*y‖ < 1) :
    FailedContraction A := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have := chart_nontrivial ht P
  obtain ⟨m,hm⟩ := Ideal.exists_maximal ((chart t).model P)
  have hz : m.comap ((chart t).ι P) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hne
    obtain ⟨n,y,he⟩ := ha x hne
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (chart_inverts P he))
  refine ⟨chart t,P,m,hm,hz,?_⟩
  rw [hz]
  intro h
  exact hn (isUnit_iff_exists_inv.mpr ((Ring.isField_iff_maximal_bot.mpr h).mul_inv_cancel
    (norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero))))

end Chart

lemma fails (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Weight Γ] {t : C} (ht : t ≠ 0) (hn : ¬ IsUnit t)
    (hd : ∀ a : C, a ≠ 0 → ∃ n : ℕ, a ∣ t^n) :
    FailedContraction (Series Γ C) :=
  fails_of_approx (norm_scalar ht) (scalar_not_unit ht hn) (fun _ => leading_clear ht hd)

end
end LocalPerfectoid.Maximal
