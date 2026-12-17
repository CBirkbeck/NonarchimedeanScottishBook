module
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Tactic.Ring

/-! # Simultaneous square and cube roots after reduced base change -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem dual [Module.Finite A B] [Module.Projective A B] :
    ∃ (n : ℕ) (e : Fin n → B) (f : Fin n → B →ₗ[A] A), ∀ b, ∑ j, f j b • e j = b := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A B
  let v := Pi.basisFun A (Fin n)
  refine ⟨n, fun j ↦ π (v j), fun j ↦ (LinearMap.proj j).comp σ, fun b ↦ ?_⟩
  have he := congrArg π (v.sum_repr (σ b))
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he.trans (LinearMap.congr_fun h b)

def liftCoeff (D : Type) [CommRing D] [Algebra A D] (l : B →ₗ[A] A) :
    D ⊗[A] B →ₗ[D] D :=
  ((Algebra.linearMap A D).comp l).liftBaseChange D

theorem dual_tensor (D : Type) [CommRing D] [Algebra A D] {n : ℕ} (e : Fin n → B)
    (f : Fin n → B →ₗ[A] A) (h : ∀ b, ∑ j, f j b • e j = b) (x : D ⊗[A] B) :
    ∑ j, liftCoeff D (f j) x ⊗ₜ[A] e j = x := by
  induction x with
  | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]
  | tmul d b =>
    have he (j : Fin n) : liftCoeff D (f j) (d ⊗ₜ[A] b) = f j b • d := by
      rw [liftCoeff, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
        Algebra.linearMap_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    simp_rw [he, smul_tmul]
    rw [← tmul_sum, h]

private lemma coeff_map {R D : Type} [CommRing R] [CommRing D] [Algebra A R] [Algebra A D]
    (l : B →ₗ[A] A) (g : R →ₐ[A] D) (t : R ⊗[A] B) :
    g (liftCoeff R l t) =
      liftCoeff D l (Algebra.TensorProduct.map g (AlgHom.id A B) t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r b => simp [liftCoeff, LinearMap.liftBaseChange_tmul]

/-- Finite projective scalar extension commutes with an arbitrary product of algebras. -/
theorem product_bijective [Module.Finite A B] [Module.Projective A B] {ι : Type}
    (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, Algebra A (D i)] :
    Function.Bijective (fun t : (∀ i, D i) ⊗[A] B ↦ fun i ↦
      Algebra.TensorProduct.map (Pi.evalAlgHom A D i) (AlgHom.id A B) t) := by
  obtain ⟨n, e, f, h⟩ := dual (A := A) (B := B)
  constructor
  · intro x y he
    have hc (j : Fin n) : liftCoeff (∀ i, D i) (f j) x = liftCoeff (∀ i, D i) (f j) y := by
      funext i
      have hh := congrFun he i
      exact (coeff_map (f j) (Pi.evalAlgHom A D i) x).trans
        ((congrArg (liftCoeff (D i) (f j)) hh).trans
          (coeff_map (f j) (Pi.evalAlgHom A D i) y).symm)
    exact (dual_tensor _ e f h x).symm.trans ((Finset.sum_congr rfl
      (fun j _ ↦ congrArg (fun r ↦ r ⊗ₜ[A] e j) (hc j))).trans (dual_tensor _ e f h y))
  intro x
  refine ⟨∑ j, (fun i ↦ liftCoeff (D i) (f j) (x i)) ⊗ₜ[A] e j, ?_⟩
  funext i
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  exact dual_tensor (D i) e f h (x i)

private lemma root_field {K : Type} [Field K] (a b : K) (h : a ^ 3 = b ^ 2) :
    ∃ x : K, x ^ 2 = a ∧ x ^ 3 = b := by
  by_cases ha : a = 0
  · subst a
    rw [zero_pow (by decide), eq_comm, sq_eq_zero_iff] at h
    exact ⟨0, by simp [h]⟩
  have he : (b / a) ^ 2 = a := by
    rw [div_pow, ← h, div_eq_iff (pow_ne_zero _ ha)]
    ring
  exact ⟨b / a, he, by rw [pow_succ, he, mul_div_cancel₀ _ ha]⟩

private lemma root_artinian {R : Type} [CommRing R] [IsReduced R] [IsArtinianRing R]
    (a b : R) (h : a ^ 3 = b ^ 2) : ∃ x : R, x ^ 2 = a ∧ x ^ 3 = b := by
  let e := IsArtinianRing.equivPi R
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
  have hs (i : MaximalSpectrum R) : (e a i) ^ 3 = (e b i) ^ 2 := by
    have hi := congrArg e h
    rw [map_pow, map_pow] at hi
    exact congrFun hi i
  choose z hz hz' using fun i ↦ root_field _ _ (hs i)
  exact ⟨e.symm z, e.injective (by rw [map_pow, e.apply_symm_apply]; exact funext hz),
    e.injective (by rw [map_pow, e.apply_symm_apply]; exact funext hz')⟩

/-- An étale algebra over a reduced base admits simultaneous square/cube roots of
compatible pairs after one injective reduced base change. -/
theorem fibre_roots [Algebra.Etale A B] [Module.Finite A B] [Module.Projective A B]
    [IsReduced A] (a b : B) (h : a ^ 3 = b ^ 2) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : IsReduced R),
      Function.Injective (algebraMap A R) ∧
      ∃ z : R ⊗[A] B, z ^ 2 = (1 : R) ⊗ₜ[A] a ∧ z ^ 3 = (1 : R) ⊗ₜ[A] b := by
  let D (q : PrimeSpectrum A) := q.asIdeal.ResidueField
  let R := ∀ q, D q
  have hi : Function.Injective (algebraMap A R) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_bot_iff.mp
    rw [← show nilradical A = ⊥ from nilradical_eq_zero A, nilradical_eq_sInf]
    intro x hx
    apply Ideal.mem_sInf.mpr
    intro q hq
    have : q.IsPrime := hq
    exact Ideal.algebraMap_residueField_eq_zero.mp (congrFun (RingHom.mem_ker.mp hx) ⟨q, hq⟩)
  have hf (q : PrimeSpectrum A) :
      ∃ z : D q ⊗[A] B, z ^ 2 = (1 : D q) ⊗ₜ[A] a ∧ z ^ 3 = (1 : D q) ⊗ₜ[A] b := by
    have : IsReduced (D q ⊗[A] B) :=
      Algebra.FormallyUnramified.isReduced_of_field (D q) _
    have : IsArtinianRing (D q ⊗[A] B) := .of_finite (D q) _
    apply root_artinian
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow, h]
  choose x hx hx' using hf
  obtain ⟨z, hz⟩ := (product_bijective (A := A) (B := B) D).2 x
  refine ⟨R, inferInstance, inferInstance, inferInstance, hi, z, ?_, ?_⟩
  · apply (product_bijective (A := A) (B := B) D).1
    funext i
    have he := congrFun hz i
    dsimp only at he ⊢
    rw [map_pow, he, hx, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · apply (product_bijective (A := A) (B := B) D).1
    funext i
    have he := congrFun hz i
    dsimp only at he ⊢
    rw [map_pow, he, hx', Algebra.TensorProduct.map_tmul, map_one]
    rfl

end ScottishTwenty.Content
end
