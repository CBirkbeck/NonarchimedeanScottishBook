module
public import LocalPerfectoid.Questions.Q20.Fold
public import LocalPerfectoid.Questions.Q20.IntegralLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Explicit compatible quotients for the projected Fourier polynomials

Write A(t) for the scaled projection of the individual Kummer term. In the
d-th power of the projection, multiply each tuple by v to the carry of
the tuple, where v is the inverse of the Kummer parameter. This gives the
folded sum. The difference from the original power is divisible by f, with
a quotient depending only on the tuple and its carry. Thus estimates on
individual coefficients control the principal quotients as well.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R] {p n m : ℕ}
    {x y : R} {ι : Type*}

def IntegralBound (S : Type*) [CommRing S] [Algebra S R] (p n : ℕ) (x : R) : Prop :=
  ∃ a : R, IsIntegral S a ∧ x = (p : R) ^ n * a

theorem IntegralBound.add (h : IntegralBound S p n x)
    (g : IntegralBound S p n y) : IntegralBound S p n (x + y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨a + b, ha.add hb, (mul_add ..).symm⟩

theorem IntegralBound.mul (h : IntegralBound S p n x) (hy : IsIntegral S y) : IntegralBound S p n
    (x * y) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a * y, ha.mul hy, mul_assoc ..⟩

theorem IntegralBound.down (h : IntegralBound S p n x) (hm : m ≤ n) : IntegralBound S p m x := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨(p : R) ^ k * a, ((isIntegral_natCast (R := S) (B := R) p).pow _).mul ha,
    by rw [pow_add, mul_assoc]⟩

theorem IntegralBound.sum (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, IntegralBound S p n (f i)) :
    IntegralBound S p n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem IntegralBound.prod_sub (s : Finset ι) (a b : ι → R) (ha : ∀ i, IsIntegral S (a i))
    (hb : ∀ i, IsIntegral S (b i)) (h : ∀ i, IntegralBound S p n (a i - b i)) :
    IntegralBound S p n ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | @insert i s hi ih =>
    have ht : IsIntegral S (∏ i ∈ s, a i) := by
      exact (integralClosure S R).prod_mem fun i _ ↦ ha i
    rw [prod_insert hi, prod_insert hi]
    convert ((h i).mul ht).add (ih.mul (hb i)) using 1
    ring

variable {K : Type*} [Fintype ι]

/-- A weighted coefficient sum over tuples. The same weight function
can be used at every level. -/
def tuples (T : Finset K) (w : (ι → K) → R) (A : K → R) : R :=
  ∑ t : ι → ↥T, (∏ i, A (t i)) * w (fun i ↦ t i)

theorem tuples_extend {T U : Finset K} (htu : T ⊆ U)
    (w : (ι → K) → R) {A : K → R} (ha : ∀ z, z ∉ T → A z = 0) :
    tuples T w A = tuples U w A := by
  let e (t : ι → ↥T) (i : ι) : ↥U := ⟨t i, htu (t i).property⟩
  have he : Function.Injective e := fun _ _ h ↦
    funext fun i ↦ Subtype.ext (congrArg (fun u : ↥U ↦ u.val) (congrFun h i))
  unfold tuples
  refine Fintype.sum_of_injective e he _ _ ?_ (fun _ ↦ rfl)
  intro t ht
  have hh : ∃ i, (t i : K) ∉ T := by
    by_contra! h
    exact ht ⟨fun i ↦ ⟨t i, h i⟩, rfl⟩
  obtain ⟨i, hi⟩ := hh
  rw [prod_eq_zero (mem_univ i) (ha _ hi), zero_mul]

theorem tuples_integral (T : Finset K) (w : (ι → K) → R) {A : K → R}
    (ha : ∀ z, IsIntegral S (A z)) (hw : ∀ t, IsIntegral S (w t)) :
    IsIntegral S (tuples T w A) := by
  apply (integralClosure S R).sum_mem
  exact fun t _ ↦ (integralClosure S R).mul_mem
    ((integralClosure S R).prod_mem (fun _ _ ↦ ha _)) (hw _)

theorem tuples_sub (T : Finset K) (w : (ι → K) → R) {A B : K → R}
    (ha : ∀ z, IsIntegral S (A z)) (hb : ∀ z, IsIntegral S (B z))
    (hw : ∀ t, IsIntegral S (w t)) (h : ∀ z, IntegralBound S p n (A z - B z)) :
    IntegralBound S p n (tuples T w A - tuples T w B) := by
  unfold tuples
  rw [← sum_sub_distrib]
  apply IntegralBound.sum
  intro t _
  rw [← sub_mul]
  exact (IntegralBound.prod_sub _ _ _ (fun i ↦ ha (t i)) (fun i ↦ hb (t i))
    (fun i ↦ h (t i))).mul (hw _)

namespace Roots
variable [NormedField K] [Fact p.Prime] (Z : Roots p K) (u v : R)

def quotient (t : ι → K) : R := u * v * ∑ i ∈ range (Z.carry t), v ^ i
def weight (t : ι → K) : R := v ^ Z.carry t

theorem quotient_integral (hu : IsIntegral S u) (hv : IsIntegral S v) (t : ι → K) :
    IsIntegral S (Z.quotient u v t) := by
  apply (hu.mul hv).mul
  exact (integralClosure S R).sum_mem fun i _ ↦ hv.pow _

theorem quotient_spec {f : R} (hu : (1 + u * f) * v = 1) (t : ι → K) :
    1 - f * Z.quotient u v t = Z.weight v t := by
  rw [quotient, weight]
  have he : -(f * (u * v)) = v - 1 := by linear_combination -hu
  rw [← mul_assoc, sub_eq_add_neg, ← neg_mul, he, mul_geom_sum, add_sub_cancel]

theorem folded_power {f : R} (hu : (1 + u * f) * v = 1) (d : ℕ) (T : Finset K) (A : K → R) :
    (∑ z ∈ T, A z) ^ d - f * tuples T (ι := Fin d) (Z.quotient u v) A =
      tuples T (ι := Fin d) (Z.weight v) A := by
  rw [← sum_attach _ A]
  change (∑ z : ↥T, A z) ^ d - _ = _
  rw [Fintype.sum_pow, tuples, tuples, mul_sum]
  rw [sub_eq_iff_eq_add, ← sum_add_distrib]
  apply sum_congr
  · congr 1
    exact Subsingleton.elim _ _
  intro t _
  rw [← Z.quotient_spec u v hu]
  ring

end Roots
end ScottishTwenty.Fourier
end
