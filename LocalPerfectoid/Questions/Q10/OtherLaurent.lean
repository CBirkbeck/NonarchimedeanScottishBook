module

public import LocalPerfectoid.Shared.OtherSeries
public import LocalPerfectoid.Questions.Q10.OtherAnalytic
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# A complete subring of a formal Laurent series ring

Let R = ℚ[Y,Z] and let σ : R → ℚ((v)) send Y to v⁻¹ and Z to v.
For series ∑ aᵢ uⁱ in R((u)) impose the condition vⁱ σ(aᵢ) ∈ ℚ[[v]]
at each degree separately. This condition is closed and multiplicative.
A unit must have leading coefficient a unit of R, hence a constant.
Applying the condition to the unit and its inverse forces order zero.
-/

@[expose] public section
namespace LocalPerfectoid.NonTate
noncomputable section
open HahnSeries LocalPerfectoid.Maximal Finset
set_option maxHeartbeats 650000

section
variable {R : Type} [CommRing R] [IsDomain R]

lemma w_int (i : ℤ) : Weight.w i = (i : ℝ) := rfl

lemma single_norm {a : R} (ha : a ≠ 0) (i : ℤ) :
    ‖HahnSeries.single i a‖ = Real.exp (-(i:ℝ)) := by
  rw [Maximal.norm_single ha,w_int]

scoped instance hahnOne : NormOneClass (HahnSeries ℤ R) where
  norm_one := by
    change ‖HahnSeries.single (0 : ℤ) (1 : R)‖ = _
    rw [single_norm one_ne_zero]; simp

lemma normH {f : HahnSeries ℤ R} (hf : f ≠ 0) :
    ‖f‖ = Real.exp (-(f.order : ℝ)) := Maximal.size_ne hf

lemma smallH (f : HahnSeries ℤ R) (i : ℤ) :
    ‖f‖ < Real.exp (-(i:ℝ)) ↔ ∀ j ≤ i, f.coeff j = 0 := Maximal.norm_lt_iff

end

abbrev Coeff := Polynomial (Polynomial ℚ)
abbrev L := HahnSeries ℤ Coeff
abbrev H := HahnSeries ℤ ℚ

def Y : Coeff := Polynomial.C Polynomial.X
def Z : Coeff := Polynomial.X
def V (n : ℤ) : H := single n 1

lemma V_mul (i j : ℤ) : V i * V j = V (i+j) := by
  rw [V,V,V,single_mul_single,one_mul]

lemma V_zero : V 0 = 1 := rfl

def spec : Coeff →+* H :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom HahnSeries.C (V (-1))) (V 1)

lemma spec_Y : spec Y = V (-1) := by simp [spec,Y]
lemma spec_Z : spec Z = V 1 := by simp [spec,Z]

def A : Subring L where
  carrier := {f | ∀ i, V i * spec (f.coeff i) ∈ ballRing H}
  zero_mem' i := by rw [coeff_zero,map_zero,mul_zero]; exact zero_mem _
  one_mem' i := by
    rw [coeff_one]
    split_ifs with hi
    · rw [hi,V_zero,map_one,one_mul]; exact one_mem _
    rw [map_zero,mul_zero]; exact zero_mem _
  add_mem' {x y} hx hy i := by
    rw [coeff_add,map_add,mul_add]; exact add_mem (hx i) (hy i)
  neg_mem' {x} hx i := by
    rw [coeff_neg,map_neg,mul_neg]; exact neg_mem (hx i)
  mul_mem' {x y} hx hy i := by
    rw [coeff_mul,map_sum,Finset.mul_sum]
    apply sum_mem
    intro ij hij
    obtain ⟨_,_,he⟩ := mem_antidiagonal.mp hij
    rw [←he,←V_mul,map_mul,mul_mul_mul_comm]
    exact mul_mem (hx _) (hy _)

lemma mem_single {a : Coeff} {n : ℤ} (h : V n * spec a ∈ ballRing H) :
    single n a ∈ A := by
  intro i
  rw [coeff_single]
  split_ifs with hi
  · exact hi.symm ▸ h
  rw [map_zero,mul_zero]
  exact zero_mem _

lemma unit_coeff {r : Coeff} (hr : IsUnit r) :
    ∃ a : ℚ, a ≠ 0 ∧ spec r = single 0 a := by
  obtain ⟨s,hs,rfl⟩ := Polynomial.isUnit_iff.mp hr
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp hs
  exact ⟨a,ha.ne_zero,by simp [spec]⟩

lemma unit_order {f : A} (hf : IsUnit f) : 0 ≤ f.val.order := by
  obtain ⟨g,hg⟩ := hf.exists_right_inv
  have h : f.val * g.val = 1 := congrArg Subtype.val hg
  have he := congrArg HahnSeries.leadingCoeff h
  rw [leadingCoeff_mul,leadingCoeff_one] at he
  obtain ⟨a,ha,hs⟩ := unit_coeff (isUnit_of_dvd_one (a := f.val.leadingCoeff)
    ⟨_,he.symm⟩)
  have hm := f.property f.val.order
  rw [←leadingCoeff_eq,hs,V,single_mul_single,one_mul,add_zero] at hm
  change ‖single f.val.order a‖ ≤ 1 at hm
  rw [single_norm ha,Real.exp_le_one_iff,neg_nonpos] at hm
  exact_mod_cast hm

lemma unit_norm {f : A} (hf : IsUnit f) : ‖f‖ = 1 := by
  obtain ⟨g,hg⟩ := hf.exists_right_inv
  have h : f.val * g.val = 1 := congrArg Subtype.val hg
  have hn := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have hm := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have he := congrArg HahnSeries.order h
  rw [order_mul hn hm,order_one] at he
  have h1 := unit_order hf
  have h2 := unit_order (isUnit_of_dvd_one (a := g) ⟨f,hg.symm.trans (mul_comm f g)⟩)
  have hz : f.val.order = 0 := by omega
  change ‖f.val‖ = 1
  rw [normH hn,hz]; simp

/-- Convergence in the order norm means eventual agreement in each
left half-line. The resulting coefficient function has bounded-below support. -/
theorem complete : CompleteSpace A := by
  refine Metric.complete_of_cauchySeq_tendsto (α := ↥A) ?_
  intro u hu
  have h (i : ℤ) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∀ j ≤ i, (u m).val.coeff j = (u n).val.coeff j := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu _ (Real.exp_pos (-(i:ℝ)))
    refine ⟨N,fun m hm n hn j hj => ?_⟩
    have ht := hN m hm n hn
    change dist (u m).val (u n).val < _ at ht
    rw [dist_eq_norm (u m).val (u n).val] at ht
    have h' := (smallH ((u m).val - (u n).val) i).mp ht j hj
    rwa [coeff_sub,sub_eq_zero] at h'
  choose N hN using h
  let a (i : ℤ) := (u (N i)).val.coeff i
  have stable (i : ℤ) (n : ℕ) (hn : N i ≤ n) (j : ℤ) (hj : j ≤ i) :
      (u n).val.coeff j = a j := by
    let m := max (N i) (N j)
    exact (hN i n hn m (le_max_left ..) j hj).trans
      (hN j m (le_max_right ..) (N j) le_rfl j le_rfl)
  have hb : BddBelow (Function.support a) := by
    refine ⟨min 0 (u (N 0)).val.order,fun j hj => le_of_not_gt (fun hj' => ?_)⟩
    obtain ⟨hj0,hjl⟩ := lt_min_iff.mp hj'
    exact hj ((stable 0 (N 0) le_rfl j hj0.le).symm.trans (coeff_eq_zero_of_lt_order hjl))
  let f : L := ⟨a,hb.isWF.isPWO⟩
  have hf : f ∈ A := fun i => (u (N i)).property i
  refine ⟨⟨f,hf⟩,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨i,hi⟩ := exists_int_gt (-Real.log ε)
  have he : Real.exp (-(i : ℝ)) < ε := by
    rw [← Real.lt_log_iff_exp_lt hε]
    exact neg_lt.mp hi
  refine ⟨N i, fun n hn => ?_⟩
  change dist (u n).val f < _
  rw [dist_eq_norm (u n).val f]
  apply lt_trans _ he
  change ‖(u n).val - f‖ < _
  exact (smallH _ i).mpr (fun j hj => by rw [coeff_sub,sub_eq_zero]; exact stable i n hn j hj)

end
end LocalPerfectoid.NonTate
