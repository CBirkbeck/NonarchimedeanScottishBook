module

public import LocalPerfectoid.Questions.Q10.OtherLaurent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
import Mathlib.Tactic.Ring

/-!
# Scottish Book 10

In the complete Laurent series subring of OtherLaurent, the elements
u and Yu are topologically nilpotent. Their products with
(1-YZ)u⁻¹ and Zu⁻¹ sum to one. Every unit has norm one.
-/

@[expose] public section
namespace LocalPerfectoid.NonTate
noncomputable section
open HahnSeries LocalPerfectoid.Maximal TauCeti.Huber TauCeti.ValuationSpectrum
set_option maxHeartbeats 900000

def x : A := ⟨single 1 1,mem_single (by
  rw [map_one,mul_one]
  change ‖single (1 : ℤ) (1 : ℚ)‖ ≤ 1
  rw [single_norm one_ne_zero, Real.exp_le_one_iff]
  simp)⟩

def y : A := ⟨single 1 Y,mem_single (by
  rw [spec_Y,V_mul,add_neg_cancel,V_zero]
  exact one_mem _)⟩

def z : A := ⟨single (-1) (1 - Y*Z),mem_single (by
  rw [map_sub,map_one,map_mul,spec_Y,spec_Z,V_mul,neg_add_cancel,V_zero,sub_self,mul_zero]
  exact zero_mem _)⟩

def w : A := ⟨single (-1) Z,mem_single (by
  rw [spec_Z,V_mul,neg_add_cancel,V_zero]
  exact one_mem _)⟩

lemma norm_le (a : Coeff) (i : ℤ) : ‖single i a‖ ≤ Real.exp (-(i:ℝ)) := by
  by_cases h : a = 0
  · rw [h,map_zero]; change Maximal.size (0 : L) ≤ _; rw [Maximal.size_zero]
    exact (Real.exp_pos _).le
  exact (single_norm h i).le

lemma high (a : Coeff) : ‖single (-1 : ℤ) a‖ * Real.exp (-1) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (norm_le a (-1)) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  simp

def data : Data A where
  r := Real.exp (-1)
  pos := Real.exp_pos _
  lt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)
  x := x
  y := y
  z := z
  w := w
  nx := by change ‖single (1 : ℤ) (1 : Coeff)‖ ≤ _; simpa only [Int.cast_one] using norm_le (1 : Coeff) 1
  ny := by change ‖single (1 : ℤ) Y‖ ≤ _; simpa only [Int.cast_one] using norm_le Y 1
  nz := high _
  nw := high _
  eq := by
    apply Subtype.ext
    change single (1 : ℤ) (1 : Coeff) * single (-1) (1-Y*Z) +
      single 1 Y * single (-1) Z = 1
    rw [single_mul_single,single_mul_single,add_neg_cancel,one_mul,←single_add,sub_add_cancel]
    rfl

lemma not_tate {R : Type} [NormedCommRing R] (h : ∀ {f : R}, IsUnit f → ‖f‖ = 1) :
    ¬ IsTateRing R := by
  intro ht
  obtain ⟨u,hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have hc := hu.isTopologicallyNilpotent
  obtain ⟨n,hn⟩ := (hc.eventually_mem (Metric.ball_mem_nhds (0 : R) one_pos)).exists
  have he : ‖u^n‖ < 1 := mem_ball_zero_iff.mp hn
  exact he.ne (h (hu.isUnit.pow n))

lemma Data.counterexample {R : Type} [NormedCommRing R] [IsDomain R] [IsUltrametricDist R]
    [CompleteSpace R] (d : Data R) (h : ∀ {f : R}, IsUnit f → ‖f‖ = 1) :
    ∃ _ : IsHuberRing R, ¬ IsTateRing R ∧ ∀ S : Pair R, (spa S.plus).Nonempty ∧
      ∀ v ∈ spa S.plus, IsAnalyticPoint v := by
  have : NormOneClass R := ⟨h isUnit_one⟩
  have : IsHuberRing R := ⟨⟨d.pair⟩⟩
  refine ⟨inferInstance,not_tate h,?_⟩
  intro S
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  obtain ⟨v,hv,-⟩ := exists_mem_spa_supp_eq_of_isMaximal S.plus S.isRingOfIntegralElements m
  exact ⟨⟨v,hv⟩,fun a _ => d.analytic a⟩

/-- **Scottish Book 10** fails even for a complete ultrametric integral
domain. Every choice of integral elements gives a nonempty analytic
spectrum, and there is no topologically nilpotent unit. -/
theorem problem10 :
    ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : IsUltrametricDist R)
      (_ : CompleteSpace R) (_ : IsHuberRing R),
      ¬ IsTateRing R ∧ ∀ S : Pair R, (spa S.plus).Nonempty ∧
        ∀ v ∈ spa S.plus, IsAnalyticPoint v := by
  have : CompleteSpace A := complete
  exact ⟨A,inferInstance,inferInstance,inferInstance,complete,data.counterexample unit_norm⟩

/-- A concrete choice of the integral subring, so the spectrum condition
also yields an existential witness with no universal quantifier on pairs. -/
theorem problem10_pair :
    ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : IsUltrametricDist R)
      (_ : CompleteSpace R) (_ : IsHuberRing R) (S : Pair R),
      ¬ IsTateRing R ∧ (spa S.plus).Nonempty ∧ ∀ v ∈ spa S.plus, IsAnalyticPoint v := by
  obtain ⟨R, _, _, _, _, _, hn, h⟩ := problem10
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Pair.powerBounded R, hn, h (Pair.powerBounded R)⟩

end
end LocalPerfectoid.NonTate
