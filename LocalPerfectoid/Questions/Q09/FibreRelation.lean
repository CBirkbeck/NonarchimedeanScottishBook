module

public import LocalPerfectoid.Questions.Q09.Perturb
public import Mathlib.RingTheory.LocalRing.Module

/-! # Spreading simple relations out of a fibre using finite cokernels -/

@[expose] public section
noncomputable section

namespace ScottishNine.Perturb
open Polynomial Algebra TensorProduct Filter Module

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  (p : Ideal A) [p.IsPrime]

local notation "K" => p.ResidueField
local notation "D" => (p.ResidueField ⊗[A] B)

/-- A finite cokernel vanishing in one fibre vanishes after clearing
denominators outside the corresponding prime, element by element. -/
theorem spread (U : Submodule A B)
    (h : ∀ x : D, U.mkQ.baseChange K x = 0) (x : B) :
    ∃ c ∉ p, c • x ∈ U := by
  have hz : Subsingleton (K ⊗[A] (B ⧸ U)) := by
    apply (subsingleton_iff_forall_eq 0).mpr
    intro z
    obtain ⟨y, rfl⟩ := U.mkQ.lTensor_surjective K U.mkQ_surjective z
    exact h y
  have hp : (⟨p, inferInstance⟩ : PrimeSpectrum A) ∉ Module.support A (B ⧸ U) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr hz
  obtain ⟨c, hc, he⟩ := (Module.notMem_support_iff'.mp hp) (U.mkQ x)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact ⟨c, hc, he⟩

/-- A fibrewise unit divides a scalar missing the prime. -/
theorem divides_scalar (z : B) (hz : IsUnit ((1 : K) ⊗ₜ[A] z)) :
    ∃ c ∉ p, ∃ y : B, z * y = algebraMap A B c := by
  let U := LinearMap.range (lmul A B z)
  have h : ∀ x : D, U.mkQ.baseChange K x = 0 := by
    have he : ∀ x : D, U.mkQ.baseChange K (((1 : K) ⊗ₜ[A] z) * x) = 0 := by
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
        have hq : U.mkQ (z * b) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
        rw [hq, tmul_zero]
    intro x
    obtain ⟨w, hw⟩ := hz.exists_right_inv
    simpa only [← mul_assoc, hw, one_mul] using he (w * x)
  obtain ⟨c, hc, y, hy⟩ := spread p U h 1
  rw [Algebra.smul_def, mul_one] at hy
  exact ⟨c, hc, y, hy⟩

/-- Reduce modulo the fibre characteristic polynomial before applying
Nakayama. Thus the coefficient at the fibre dimension is still nonzero. -/
theorem spread_powers (z : B)
    (hz : Algebra.adjoin K ({(1 : K) ⊗ₜ[A] z} : Set D) = ⊤) :
    let n := finrank K D
    ∃ c ∉ p, ∃ f : A[X], f.degree < n ∧ aeval z f = c • z ^ n := by
  intro n
  let b := (1 : K) ⊗ₜ[A] z
  let U := Submodule.map (aeval z : A[X] →ₐ[A] B).toLinearMap (degreeLT A n)
  let F := (lmul K D b).charpoly
  have h : ∀ x : D, U.mkQ.baseChange K x = 0 := by
    intro x
    obtain ⟨f, rfl⟩ := Algebra.adjoin_mem_exists_aeval K b
      (a := x) (by rw [hz]; exact Algebra.mem_top)
    have hF : aeval b F = 0 := Algebra.aeval_self_charpoly_lmul _
    have hdeg : (f %ₘ F).degree < n := by
      have hlt := degree_modByMonic_lt f (LinearMap.charpoly_monic (lmul K D b))
      rwa [degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero,
        LinearMap.charpoly_natDegree] at hlt
    have he := congrArg (aeval b) (modByMonic_add_div f F)
    rw [map_add, map_mul, hF, zero_mul, add_zero] at he
    rw [← he, aeval_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : i < n
    · let ρ : B →ₐ[A] D := Algebra.TensorProduct.includeRight
      have hb : b ^ i = (1 : K) ⊗ₜ[A] (z ^ i) := (map_pow ρ z i).symm
      have hu : z ^ i ∈ U := by
        refine ⟨X ^ i, mem_degreeLT.mpr ?_, ?_⟩
        · have : Nontrivial A := (algebraMap A K).domain_nontrivial
          rw [degree_X_pow]
          exact WithBot.coe_lt_coe.mpr hi
        · exact (map_pow (aeval z) X i).trans (by rw [aeval_X])
      have hq : U.mkQ (z ^ i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
      rw [hb, LinearMap.baseChange_tmul, hq, tmul_zero, smul_zero]
    · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr (le_of_not_gt hi))),
        zero_smul]
  obtain ⟨c, hc, f, hf, he⟩ := spread p U h (z ^ n)
  exact ⟨c, hc, f, mem_degreeLT.mp hf, he⟩

/-- A polynomial of degree at most the fibre rank vanishing at a
separating element has simple roots in the fibre. -/
theorem fibre_separable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [Module.Finite k R] [Etale k R] {x : R}
    (h : Function.Injective (fun σ : R →ₐ[k] AlgebraicClosure k ↦ σ x))
    {F : k[X]} (hF : F ≠ 0) (he : aeval x F = 0) (hd : F.natDegree ≤ finrank k R) :
    F.Separable := by
  let f (σ : R →ₐ[k] AlgebraicClosure k) : F.rootSet (AlgebraicClosure k) :=
    ⟨σ x, (mem_rootSet_of_ne hF).mpr (by rw [aeval_algHom_apply, he, map_zero])⟩
  have hf : Function.Injective f := fun _ _ eq ↦ h (congrArg Subtype.val eq)
  apply (card_rootSet_eq_natDegree_iff_of_splits («K» := AlgebraicClosure k)
    hF (IsAlgClosed.splits _)).mp
  rw [← Nat.card_eq_fintype_card]
  refine le_antisymm (F.ncard_rootSet_le _) (hd.trans ?_)
  rw [← card_points k R]
  exact Nat.card_le_card_of_injective f hf

variable [Etale A B]

/-- A relation in the original algebra whose leading coefficient and
derivative become units on a principal neighbourhood of the fibre. -/
theorem relation (z : B)
    (hz : Function.Injective (fun σ : D →ₐ[K] AlgebraicClosure K ↦ σ (1 ⊗ₜ[A] z))) :
    ∃ F : A[X], F.natDegree = finrank K D ∧ F.leadingCoeff ∉ p ∧ aeval z F = 0 ∧
      ∃ c ∉ p, ∃ y : B, aeval z F.derivative * y = algebraMap A B c := by
  let n := finrank K D
  obtain ⟨c, hc, f, hf, he⟩ := spread_powers p z (primitive hz)
  let F := C c * X ^ n - f
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ p.zero_mem)
  have hdeg : F.natDegree = n := by
    apply natDegree_eq_of_degree_eq_some
    exact (degree_sub_eq_left_of_degree_lt
      (hf.trans_eq (degree_C_mul_X_pow n hc0).symm)).trans (degree_C_mul_X_pow n hc0)
  have hcoeff : F.coeff n = c := by
    unfold F
    rw [coeff_sub, coeff_C_mul_X_pow, coeff_eq_zero_of_degree_lt hf, ite_eq_left_iff.mpr (by simp),
      sub_zero]
  have hrel : aeval z F = 0 := by
    unfold F
    rw [map_sub, map_mul, aeval_C, map_pow, aeval_X, he, Algebra.smul_def, sub_self]
  refine ⟨F, hdeg, by rwa [leadingCoeff, hdeg, hcoeff], hrel, divides_scalar p _ ?_⟩
  let ρ : B →ₐ[A] D := Algebra.TensorProduct.includeRight
  let G := F.map (algebraMap A K)
  have hG : G ≠ 0 := by
    intro h
    have hs := congrArg (fun q : K[X] ↦ q.coeff n) h
    change (F.map (algebraMap A K)).coeff n = (0 : K[X]).coeff n at hs
    rw [coeff_map, hcoeff, coeff_zero] at hs
    exact hc (Ideal.algebraMap_residueField_eq_zero.mp hs)
  have heG : aeval (ρ z) G = 0 := by
    unfold G
    rw [aeval_map_algebraMap, aeval_algHom_apply, hrel, map_zero]
  have hs : IsCoprime G G.derivative :=
    fibre_separable hz hG heG ((natDegree_map_le).trans hdeg.le)
  have hu := hs.map (aeval (ρ z)).toRingHom
  change IsCoprime (aeval (ρ z) G) (aeval (ρ z) G.derivative) at hu
  rw [heG, isCoprime_zero_left, show G = F.map _ from rfl, derivative_map,
    aeval_map_algebraMap, aeval_algHom_apply] at hu
  exact hu

/-- Clear a fraction in the fibre without lifting its inverse. Every
choice of a scalar multiple of the inverse works, provided the scalar
misses the prime. -/
theorem fraction_relation (g z : B) {w : A} (hw : w ∉ p) (hz : g * z = algebraMap A B w)
    (d : Dˣ) (hd : (d : D) = 1 ⊗ₜ[A] g)
    (f u : B) (hs : Function.Injective (fun σ : D →ₐ[K] AlgebraicClosure K ↦
      σ (((1 : K) ⊗ₜ[A] f) * ↑d⁻¹ + (1 : K) ⊗ₜ[A] u))) :
    let b := f * z + algebraMap A B w * u
    ∃ F : A[X], F.natDegree = finrank K D ∧ F.leadingCoeff ∉ p ∧ aeval b F = 0 ∧
      ∃ c ∉ p, ∃ y : B, aeval b F.derivative * y = algebraMap A B c := by
  intro b
  let ρ : B →ₐ[A] D := Algebra.TensorProduct.includeRight
  have hρ : ρ (algebraMap A B w) = algebraMap K D (algebraMap A K w) :=
    (ρ.commutes _).trans (IsScalarTower.algebraMap_apply A K D w)
  have he : ρ z = algebraMap K D (algebraMap A K w) * ↑d⁻¹ := by
    apply d.isUnit.mul_right_inj.mp
    rw [mul_left_comm, Units.mul_inv, mul_one]
    rw [hd]
    change ρ g * ρ z = _
    rw [← map_mul, hz, hρ]
  have hb : ρ b = algebraMap K D (algebraMap A K w) * (ρ f * ↑d⁻¹ + ρ u) := by
    unfold b
    rw [map_add, map_mul, map_mul, hρ, he]
    ring
  apply relation p b
  intro σ τ h
  change σ (ρ b) = τ (ρ b) at h
  rw [hb, map_mul σ, map_mul τ, AlgHom.commutes, AlgHom.commutes] at h
  have hne : algebraMap A K w ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hw
  exact hs (mul_left_cancel₀ ((_root_.map_ne_zero _).mpr hne) h)

open TauCeti.Huber

/-- Spread the whole perturbed system out of the fibre. The first
index encodes q/g', and the others encode fᵢ/g' + u. All numerators,
scalar denominators, polynomial relations and witnesses are in the
original rings before localization. No choice of a free basis is needed. -/
theorem spread_fibre [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (hc : Continuous (algebraMap A B)) {q : A} (hq : IsUnit q)
    (g : B) {ι : Type*} [Finite ι] (f : ι → B) :
    ∃ δ u : B, IsTopologicallyNilpotent δ ∧ IsTopologicallyNilpotent u ∧
      ∃ w ∉ p, ∃ z : B, (g + algebraMap A B q * δ) * z = algebraMap A B w ∧
      ∀ i : Option ι,
        let b := i.elim (algebraMap A B q * z) (fun j ↦ f j * z + algebraMap A B w * u)
        ∃ F : A[X], F.natDegree = finrank K D ∧ F.leadingCoeff ∉ p ∧ aeval b F = 0 ∧
          ∃ c ∉ p, ∃ y : B, aeval b F.derivative * y = algebraMap A B c := by
  obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨a, _, n, _, l, _, m, _, hδ, hu, d, hd, hd', hf, _⟩ := fibre K hc ht hq g f 0
  let δ := (algebraMap A B t) ^ n * a + (algebraMap A B t) ^ l
  let u := (algebraMap A B t) ^ m * a
  let g' := g + algebraMap A B q * δ
  have hg' : IsUnit ((1 : K) ⊗ₜ[A] g') := ⟨d, hd⟩
  obtain ⟨w, hw, z, hz⟩ := divides_scalar p g' hg'
  refine ⟨δ, u, hδ, hu, w, hw, z, hz, ?_⟩
  rintro (_ | i)
  · have hh := separates_inverse (d := d) (hq.map (algebraMap A K)).ne_zero hd'
    have hq' : (1 : K) ⊗ₜ[A] (algebraMap A B q) = algebraMap K D (algebraMap A K q) :=
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] D).commutes q).trans
        (IsScalarTower.algebraMap_apply A K D q)
    have h := fraction_relation p g' z hw hz d hd (algebraMap A B q) 0
      (by rw [hq', tmul_zero, add_zero]; exact hh)
    simp only [mul_zero, add_zero] at h
    exact h
  · exact fraction_relation p g' z hw hz d hd (f i) u (hf i)

end ScottishNine.Perturb
end
