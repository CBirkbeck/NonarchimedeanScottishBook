module

public import LocalPerfectoid.Questions.Q05.FiveNegativeConstants
public import LocalPerfectoid.Questions.Q05.FiveChartMatch
public import LocalPerfectoid.Questions.Q05.FiveTate
public import TauCeti.RingTheory.WittVector.PadicInt
import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
namespace ScottishFive
open TauCeti.Huber UniformSpace
open scoped nonZeroDivisors TensorProduct ScottishBookTame.Model
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Polynomial

/-- Witt vectors on this product identify with the product of Witt vectors,
via evaluation of the Witt coordinates. -/
def wittProductEquiv {R K : Type*} [CommRing R] [CommRing K] (e : R ≃+* (ℕ → K)) :
    WittVector p R ≃+* (ℕ → WittVector p K) :=
  RingEquiv.ofBijective
    (RingHom.pi (fun i => WittVector.map ((Pi.evalRingHom (fun _ : ℕ => K) i).comp
      e.toRingHom))) <| by
    constructor
    · intro x y h
      apply WittVector.ext
      intro j
      apply e.injective
      funext i
      exact congrArg (fun a : ℕ → WittVector p K => (a i).coeff j) h
    · intro x
      refine ⟨WittVector.mk p (fun j => e.symm (fun i => (x i).coeff j)), ?_⟩
      funext i
      apply WittVector.ext
      intro j
      exact congrFun (e.apply_symm_apply (fun i => (x i).coeff j)) i

theorem wittProductEquiv_padicInt {R K : Type*} [CommRing R] [CommRing K] [CharP R p]
    [CharP K p] (e : R ≃+* (ℕ → K)) (z : ℤ_[p]) (i : ℕ) :
    wittProductEquiv p e (TauCeti.WittVector.padicIntHom p R z) i =
      TauCeti.WittVector.padicIntHom p K z :=
  TauCeti.WittVector.map_padicIntHom p
    ((Pi.evalRingHom (fun _ : ℕ => K) i).comp e.toRingHom) z

omit [Fact p.Prime] in
private theorem tensor_nonZeroDivisors {S D : Type*} [CommRing S] [CommRing D]
    [Module.Flat ℤ D] (hp : (p : S) ∈ nonZeroDivisors S) :
    (p : S ⊗[ℤ] D) ∈ nonZeroDivisors _ := by
  let f : S →ₗ[ℤ] S := LinearMap.mul ℤ S (p:S)
  have hf : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply hp.1
    rw [mul_sub, sub_eq_zero]
    exact h
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := D) f hf
  have he (x : S ⊗[ℤ] D) : f.rTensor D x = (p : S ⊗[ℤ] D) * x := by
    induction x using TensorProduct.inductionOn with
    | tmul s d =>
      rw [LinearMap.rTensor_tmul,
        ← map_natCast (Algebra.TensorProduct.includeLeft (R:=ℤ) (A:=S) (B:=D) (S:=ℤ)),
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply h
  rw [he, mul_comm, hx, map_zero]

theorem extended_nonZeroDivisors {R : Type} [CommRing R]
    (e : R ≃+* (ℕ → coeffPlus (ScottishBookTame.Model.K p))) :
    (p : WittVector p R ⊗[ℤ] BranchBase iterPoly) ∈ nonZeroDivisors _ := by
  have : Module.IsTorsionFree ℤ (BranchBase iterPoly) :=
    Function.Injective.moduleIsTorsionFree (BranchBase iterPoly).subtype
      Subtype.val_injective (fun _ _ => rfl)
  apply tensor_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply (wittProductEquiv p e).injective
  rw [map_zero]
  funext i
  have h := congrArg (wittProductEquiv p e) hx
  rw [map_mul, map_natCast, map_zero] at h
  have : CharP (coeffPlus (ScottishBookTame.Model.K p)) p :=
    ((coeffPlus _).subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  apply WittVector.eq_zero_of_p_mul_eq_zero
  exact congrFun h i

private theorem product_bad_chart {S K : Type*} [CommRing S] [CommRing K] [IsDomain K]
    [CharP K p] [PerfectRing K p] (e : S ≃+* (ℕ → WittVector p K))
    (t : ℕ → K) (ht : ∀ i, aeval (t i) (iterPoly i) = 0) :
    ¬Controlled p (negativeChart iterPoly p (e.symm (fun i => WittVector.teichmuller p (t i)))) := by
  let d (i j : ℕ) : WittVector p K := if j = i then 1 else 0
  let r (i : ℕ) := (Pi.evalRingHom (fun _ : ℕ => WittVector p K) i).comp e.toRingHom
  let z := e.symm (fun i => WittVector.teichmuller p (t i))
  have hn : ¬IsUnit (p : WittVector p K) := by
    intro h
    have hu := h.map WittVector.constantCoeff
    rw [map_natCast, CharP.cast_eq_zero] at hu
    exact not_isUnit_zero hu
  refine five_negative iterPoly p (WittVector.p_ne_zero p K) hn iterPoly_ne_zero z
    (fun i => e.symm (d i)) ?_ ?_ r ?_
  · intro i
    apply IsIdempotentElem.map
    unfold IsIdempotentElem
    funext j
    by_cases h : j = i <;> simp [d, h]
  · intro i
    have h : (p : WittVector p K) ∣ r i (aeval z (iterPoly i)) := by
      rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        ← WittVector.constantCoeff_apply]
      let f : S →ₐ[ℤ] K := (WittVector.constantCoeff.comp (r i)).toIntAlgHom
      change f (aeval z (iterPoly i)) = 0
      rw [← aeval_algHom_apply]
      have hfi : f z = t i := by
        change WittVector.constantCoeff (e z i) = t i
        rw [show e z = _ from e.apply_symm_apply _]
        rfl
      rw [hfi, ht]
    obtain ⟨a,ha⟩ := h
    rw [← map_dvd_iff e, map_natCast, map_mul, RingEquiv.apply_symm_apply]
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simpa [r, d] using ha
    · simp [hj, d]
  · intro i
    simp [r, d]

/-- The completed Tate ring obtained from the dense branch model after
Witt base extension fails stable uniformity, for the integer subring of
any pair with the indicated product decomposition. -/
theorem extended_not_stablyUniform {R : Type} [CommRing R]
    (e : R ≃+* (ℕ → coeffPlus (ScottishBookTame.Model.K p))) :
    ¬IsStablyUniform (Completion
      (TateModel p (WittVector p R ⊗[ℤ] BranchBase iterPoly))) := by
  classical
  have : CharP (coeffPlus (ScottishBookTame.Model.K p)) p :=
    ((coeffPlus _).subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  choose t ht using fun i => iterPoly_surjective (ScottishBookTame.Model.K p) i 0
  let z := (wittProductEquiv p e).symm (fun i => WittVector.teichmuller p (t i))
  rw [TateModel.complete_uniform_iff]
  exact not_uniformCharts_of_not_controlled _ p (extended_nonZeroDivisors p e)
    _ (TateModel.pair_ring p _) (TateModel.pair_ideal p _)
    {badNumerator iterPoly z, (p : WittVector p R ⊗[ℤ] BranchBase iterPoly)}
    (p : WittVector p R ⊗[ℤ] BranchBase iterPoly) (by simp)
    (product_bad_chart p (wittProductEquiv p e) t ht)

end
end ScottishFive
