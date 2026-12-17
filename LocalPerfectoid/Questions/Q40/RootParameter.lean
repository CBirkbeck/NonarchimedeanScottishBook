module

public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
import all LocalPerfectoid.Shared.SharpApproximation
public import TauCeti.RingTheory.Huber.Pair.Complete
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Integral parameters with compatible roots

A parameter invertible on the generic fibre can be made into a compatible
system of roots by changing it by a principal unit. The roots and the
unit lie in the given plus ring, which may be smaller than the ring of
power-bounded elements.
-/

public section
namespace ScottishForty
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open LocalPerfectoid.ScottishBook.Step.Approximation

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    {A : Subring R} (hA : IsRingOfIntegralElements A)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]

include hA in
private theorem principal_unit [IsUniform R] (x : A)
    (hx : IsTopologicallyNilpotent (x : R)) : IsUnit (1 - x) := by
  have := hA.isAdicComplete_span_singleton_of_isTopologicallyNilpotent hx
  have h := IsAdicComplete.le_jacobson (Ideal.span {x}) (Ideal.mem_span_singleton_self x)
  simpa [sub_eq_add_neg, add_comm] using Ring.mem_jacobson_iff.mp h (-1)

include hA in
/-- An integral parameter invertible on the generic fibre is the product of
a principal unit and the first term of a compatible system of roots in the
specified plus ring. -/
theorem root_parameter (q : A) (hq : IsUnit (q : R)) :
    ∃ (h : Aˣ) (t : ℕ → A), q = ↑h * t 0 ∧ (∀ n, t (n+1)^p = t n) ∧
      IsTopologicallyNilpotent ((h : A).val - 1) := by
  let := IsPerfectoidTateRing.isUniform p (R := R)
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := R)
  let b := hq.unit
  have hb : (b : R) = q := hq.unit_spec
  have hs := π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.mul_const (↑b⁻¹ : R)
  rw [zero_mul] at hs
  obtain ⟨k,hk⟩ := (hs.eventually_mem
    ((isOpen_powerBoundedSubring R).mem_nhds (zero_mem _))).exists
  let g : powerBoundedSubring R := ⟨q, hA.le_powerBoundedSubring q.property⟩
  obtain ⟨z,⟨r,hr,ht⟩,u,hu,he⟩ := approximate_integral g π k
  have ht₁ : IsPowerBounded (u.val * ↑b⁻¹) := by
    refine controlled_of_mem hu (RingHom.id R) continuous_id b ?_ ?_
    · change IsPowerBounded (q.val * ↑b⁻¹)
      rw [← hb, Units.mul_inv]
      exact isPowerBounded_one
    · change IsPowerBounded (((π.rootPB 0 ^ k : powerBoundedSubring R) : R) * ↑b⁻¹)
      rw [Subring.coe_pow, π.coe_rootPB]
      exact mem_powerBoundedSubring.mp hk
  have ht₂ := ht₁.isTopologicallyNilpotent_mul
    π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
  let x : A := ⟨_,hA.mem_of_isTopologicallyNilpotent ht₂⟩
  have hz : (1 - x : A).val * q.val = z.val := by
    change (1 - u.val * ↑b⁻¹ * π.root 0) * q.val = z.val
    have e := congrArg Subtype.val he
    change q.val = z.val + (π.rootPB 0).val * u.val at e
    rw [π.coe_rootPB] at e
    rw [sub_mul, one_mul, mul_right_comm _ (π.root 0), mul_assoc u.val,
      ← hb, Units.inv_mul, mul_one, mul_comm u.val, hb, e, add_sub_cancel_right]
  have hm (n : ℕ) : (r n).val ∈ A := by
    apply hA.mem_of_pow_mem (pow_pos hp.out.pos n)
    rw [← Subring.coe_pow, root_pow ht, hr, ← hz]
    exact A.mul_mem (1-x : A).property q.property
  let t : ℕ → A := fun n ↦ ⟨_,hm n⟩
  let v := (principal_unit hA x ht₂).unit
  have hv : (v : A) = 1 - x := rfl
  have heq : (v : A) * q = t 0 := by
    apply Subtype.ext
    change (1 - x : A).val * q.val = (r 0).val
    rw [hr, hz]
  refine ⟨v⁻¹,t,?_,fun n ↦ Subtype.ext (congrArg (fun z : powerBoundedSubring R ↦ z.val) (ht n)),?_⟩
  · rw [← heq, ← mul_assoc, Units.inv_mul, one_mul]
  · have hx := (hA.isPowerBounded_of_mem (↑v⁻¹ : A).property).isTopologicallyNilpotent_mul ht₂
    have hx' : ((↑v⁻¹ : A) * x) = ↑v⁻¹ - 1 := by
      conv_lhs => rhs; rw [show x = 1 - v.val by rw [hv, sub_sub_cancel]]
      rw [mul_sub, mul_one, Units.inv_mul]
    change IsTopologicallyNilpotent ((↑v⁻¹ - 1 : A).val)
    rw [← hx']
    exact hx

end ScottishForty
