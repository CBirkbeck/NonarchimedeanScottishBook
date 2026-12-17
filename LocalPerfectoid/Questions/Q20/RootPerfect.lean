module

public import LocalPerfectoid.Questions.Q20.EtaleLattice
public import TauCeti.RingTheory.AdicCompletion.Finite
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! # Integral perfectoid group rings of cyclic groups of order prime to `p` -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Finset
open scoped nonZeroDivisors

variable {p n : ℕ} [hp : Fact p.Prime] {S B : Type} [CommRing S] [CommRing B] [Algebra S B]

private theorem dvd_sum_pow {ι : Type} (d : B) (hd : d ∣ (p : B)) (x : ι → B) (U : Finset ι) :
    d ∣ (∑ i ∈ U, x i) ^ p - ∑ i ∈ U, x i ^ p := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | @insert i U hi ih =>
    rw [sum_insert hi, sum_insert hi]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (x i) (∑ j ∈ U, x j)
    rw [hr, show x i ^ p + (∑ j ∈ U, x j) ^ p + (p : B) * x i * (∑ j ∈ U, x j) * r -
        (x i ^ p + ∑ j ∈ U, x j ^ p) =
        ((∑ j ∈ U, x j) ^ p - ∑ j ∈ U, x j ^ p) + (p : B) * (x i * (∑ j ∈ U, x j) * r)
        by ring]
    exact dvd_add ih (dvd_mul_of_dvd_left hd _)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι S B)

private theorem coeff_dvd (a : S) (x : B) :
    algebraMap S B a ∣ x ↔ ∀ i, a ∣ b.equivFun x i := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  intro h
  choose w hw using h
  refine ⟨b.equivFun.symm w, b.equivFun.injective ?_⟩
  rw [← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
  exact funext hw

/-- A finite free extension inherits the perfectoid property if after applying one
algebra endomorphism the basis elements become exact `p`-th roots of themselves. -/
theorem perfectoid_of_basis (ν : B →ₐ[S] B) (hν : ∀ i, ν (b i) ^ p = b i)
    (v : S) [IsAdicComplete (Ideal.span {v}) S] (hr : v ∈ S⁰)
    (hd : v ^ p ∣ (p : S)) (hs : ∀ x : S, ∃ y, v ^ p ∣ x - y ^ p)
    (hi : ∀ x : S, v ^ p ∣ x ^ p → v ∣ x) : IsIntegralPerfectoid p B := by
  have : Module.Finite S B := Module.Finite.of_basis b
  have : Module.Free S B := Module.Free.of_basis b
  have : IsAdicComplete (Ideal.span {v}) B := IsAdicComplete.of_finite_projective _ _
  have hb := (IsAdicComplete.map_algebraMap_iff (S := B) (Ideal.span {v}) B).mpr this
  rw [Ideal.map_span, Set.image_singleton] at hb
  have hr' : algebraMap S B v ∈ B⁰ := by
    have aux : ∀ x : B, algebraMap S B v * x = 0 → x = 0 := by
      intro x hx
      rw [← Algebra.smul_def] at hx
      apply b.equivFun.injective
      rw [map_zero]
      funext i
      have hh := congrArg (fun y ↦ b.equivFun y i) hx
      rw [map_smul, map_zero, Pi.smul_apply, smul_eq_mul] at hh
      exact (mem_nonZeroDivisors_iff.mp hr).1 _ hh
    exact mem_nonZeroDivisors_iff.mpr ⟨aux, fun x hx ↦ aux x ((mul_comm _ _).trans hx)⟩
  have hd' := map_dvd (algebraMap S B) hd
  rw [map_pow, map_natCast] at hd'
  have hpow (c : ι → S) : (algebraMap S B v) ^ p ∣
      (ν (b.equivFun.symm c)) ^ p - b.equivFun.symm (fun i ↦ c i ^ p) := by
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
    have ht (i : ι) : (ν (c i • b i)) ^ p = c i ^ p • b i := by
      rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_pow, mul_pow, hν]
    simpa only [ht] using dvd_sum_pow _ hd' (fun i ↦ ν (c i • b i)) univ
  apply IsIntegralPerfectoid.of_bijective_frobeniusModPow (hdvd := hd') hr'
  constructor
  · rw [frobeniusModPow_injective_iff]
    intro x hx
    have hνx := map_dvd ν hx
    rw [map_pow, ν.commutes, map_pow] at hνx
    have h := hpow (b.equivFun x)
    rw [LinearEquiv.symm_apply_apply] at h
    have h' := dvd_sub hνx h
    rw [sub_sub_cancel, ← map_pow] at h'
    have hc := (coeff_dvd b _ _).mp h'
    rw [LinearEquiv.apply_symm_apply] at hc
    exact (coeff_dvd b _ _).mpr (fun i ↦ hi _ (hc i))
  · rw [frobeniusModPow_surjective_iff]
    intro x
    choose w hw using fun i ↦ hs (b.equivFun x i)
    refine ⟨ν (b.equivFun.symm w), ?_⟩
    have hx : (algebraMap S B v) ^ p ∣ x - b.equivFun.symm (fun i ↦ w i ^ p) := by
      rw [← map_pow, coeff_dvd b, map_sub, LinearEquiv.apply_symm_apply]
      exact hw
    have h' := dvd_sub hx (hpow w)
    rwa [sub_sub_sub_cancel_right] at h'

/-- The exact integral group ring of a cyclic group of order prime to `p` over the
power-bounded subring of a perfectoid Tate ring is integral perfectoid. -/
theorem root_perfectoid (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] (hn : n ≠ 0) (hc : n.Coprime p) :
    IsIntegralPerfectoid p (AdjoinRoot (X ^ n - 1 : (powerBoundedSubring A)[X])) := by
  let S := powerBoundedSubring A
  obtain ⟨v, hv, hd, hs, hi⟩ :=
    IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have : IsAdicComplete (Ideal.span {v}) (S) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isAdicComplete_span_singleton v hv
  have hr : v ∈ (S)⁰ := mem_nonZeroDivisors_of_injective
    (show Function.Injective (algebraMap (S) A) from Subtype.val_injective)
    hv.isUnit.mem_nonZeroDivisors
  let _ : NeZero n := ⟨hn⟩
  let q := ((p : ZMod n)⁻¹).val
  have hm : p * q ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv hc.symm
  let f : (S)[X] := X ^ n - 1
  have hf : f.Monic := monic_X_pow_sub_one hn
  let B := AdjoinRoot f
  let ξ := AdjoinRoot.root f
  have hξ : ξ ^ n = 1 := by
    have h := AdjoinRoot.eval₂_root f
    simpa only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, sub_eq_zero] using h
  have he : (ξ ^ q) ^ p = ξ := by
    rw [← pow_mul, mul_comm, pow_eq_pow_of_modEq hm hξ, pow_one]
  have heval : f.eval₂ (Algebra.ofId (S) B : (S) →+* B) (ξ ^ q) = 0 := by
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    rw [pow_right_comm, hξ, one_pow, sub_self]
  let ν := AdjoinRoot.liftAlgHom f (Algebra.ofId (S) B) (ξ ^ q) heval
  refine perfectoid_of_basis (AdjoinRoot.powerBasis' hf).basis ν ?_ v hr hd hs hi
  intro i
  rw [PowerBasis.basis_eq_pow, map_pow, pow_right_comm, AdjoinRoot.powerBasis'_gen]
  unfold ν
  rw [AdjoinRoot.liftAlgHom_root, he]

end ScottishTwenty.Tame
end
