module
public import LocalPerfectoid.Questions.Q18.EighteenMain
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter Polynomial
noncomputable section
private theorem jacobson_unit {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    {x : R} (hx : x ∈ Ring.jacobson R) {y : D} (hy : IsIntegral R y) :
    IsUnit (algebraMap R D x * y + 1) := by
  let S := integralClosure R D
  have hx' : algebraMap R S x ∈ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot]
    apply Ideal.mem_sInf.mpr
    intro I hI
    have : I.IsMaximal := hI.2
    exact Ring.jacobson_le_of_isMaximal (I.under R) hx
  have hu := (Ring.mem_jacobson_iff.mp hx' ⟨y,hy⟩).map S.val
  rw [map_add,map_mul,map_one] at hu
  exact hu

/-- The test polynomial has invertible derivative at its root. -/
theorem test_etale {A : Type} [CommRing A] (p : ℕ) [hp : Fact p.Prime]
    (R : Subring A) {π a e : A} (hπ : π ∈ R) (hu : IsUnit π) (he : e ∈ R)
    (hpe : (p:A) = π^(2*p+2)*e)
    (hrad : ∀ r ∈ R, ∃ v ∈ R, (π*r+1)*v = 1) (ha : a ∈ R) :
    Algebra.Etale A (testRing p π a) := by
  apply (test_monic hp.out.one_lt π a).etale_adjoinRoot_iff.mpr
  apply separable_iff_isUnit_mk_derivative.mpr
  have hj : (⟨π,hπ⟩ : R) ∈ Ring.jacobson R := by
    apply Ring.mem_jacobson_iff.mpr
    intro r
    obtain ⟨v,hv,hve⟩ := hrad r r.property
    exact IsUnit.of_mul_eq_one (⟨v,hv⟩ : R) (Subtype.ext hve)
  let f := testPoly p π a
  let z := AdjoinRoot.root f
  let φ := AdjoinRoot.of f
  have hz : IsIntegral R z := test_integral p R hπ ha
  have hw : IsIntegral R (-(φ π * φ e * z^(p-1))) :=
    ((isIntegral_algebraMap (R := R) (x := ⟨π,hπ⟩)).mul
      (isIntegral_algebraMap (R := R) (x := ⟨e,he⟩)) |>.mul (hz.pow _) |>.neg)
  have hw' : IsUnit (φ π * -(φ π * φ e * z^(p-1)) + 1) := jacobson_unit hj hw
  have hu' := ((hu.map φ).pow (2*p)).neg.mul hw'
  unfold testPoly
  rw [derivative_sub,derivative_X_pow,derivative_add,derivative_C,derivative_mul,
    derivative_C,derivative_X,zero_mul,zero_add,mul_one,add_zero,map_sub,map_mul,
    AdjoinRoot.mk_C,AdjoinRoot.mk_C,map_pow (AdjoinRoot.mk _),AdjoinRoot.mk_X]
  change IsUnit (φ p * z^(p-1) - φ (π^(2*p)))
  rw [hpe,map_mul,map_pow,map_pow,pow_add]
  convert hu' using 1
  ring

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]
variable (p : ℕ) [Fact p.Prime] (L : ℕ → Subring B)

/-- Every algebra used in the trace test is finite free and étale, even
before passing to a higher level to obtain the trace witness. -/
theorem level_etale {A : Subring B} (hc : IsClosed (A : Set B)) {π : B}
    (h : Small p A π) {a : A} (ha : a ∈ integers A) :
    let D := testRing p (⟨π,h.1⟩ : A) a
    Module.Finite A D ∧ Module.Free A D ∧ Algebra.Etale A D := by
  obtain ⟨v,hv,hve⟩ := h.2.2.1
  obtain ⟨e,he,hbe,hpe⟩ := h.2.2.2
  exact ⟨inferInstance, inferInstance,
    test_etale p (integers A) (e := ⟨e,he⟩) h.mem_pb
      (IsUnit.of_mul_eq_one (⟨v,hv⟩ : A) (Subtype.ext hve)) hbe
      (Subtype.ext hpe) (small_jacobson p hc h) ha⟩

end
end ScottishEighteen

namespace LocalPerfectoid.ScottishBook
open ScottishEighteen TauCeti TauCeti.Huber TauCeti.Perfectoid

/-- Problem 18. A criterion purely on finite levels of a tower with
spectral completion B. A single family of degree-p finite étale test
algebras suffices (see `ScottishEighteen.level_etale`). The hypothesis on
p holds over a mixed- or equal-characteristic nonarchimedean field. -/
theorem problem18 {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]
    (p : ℕ) [Fact p.Prime] (L : ℕ → Subring B) (hL : Monotone L)
    (hc : ∀ n, IsClosed (L n : Set B)) (hd : Dense (⋃ n, (L n : Set B)))
    (hpB : IsUnit (p:B) ∨ (p:B) = 0) :
    IsPerfectoidTateRing p B ↔ ∃ n π, Small p (L n) π ∧ LevelTraces p L n π :=
  perfectoid_iff_traces p L hL hc hd hpB

end LocalPerfectoid.ScottishBook
