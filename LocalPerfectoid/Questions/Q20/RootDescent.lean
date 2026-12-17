module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import LocalPerfectoid.Questions.Q20.FibreRoots
public import LocalPerfectoid.Questions.Q20.IntegralLift
public import LocalPerfectoid.Questions.Q20.ContentDetect
public import LocalPerfectoid.Questions.Q20.SwanFibre

/-! # Descent of a simultaneous root along an integral extension of the base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TensorProduct Polynomial Descent

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B]

local notation "D" => R ⊗[A] B
local notation "i" => algebraMap A R

/-- A scalar coordinate of a simultaneous root on an integral extension
already belongs to the Swan base. -/
theorem descend_coord [Algebra.IsIntegral A R] [IsReduced R]
    (hi : Function.Injective (algebraMap A R)) (hs : SwanSeminormal A)
    (z : D) (a b : B) (ha : z ^ 2 = (1 : R) ⊗ₜ[A] a) (hb : z ^ 3 = (1 : R) ⊗ₜ[A] b)
    (l : B →ₗ[A] A) :
    ∃ x : A, i x = ((Algebra.linearMap A R).comp l).liftBaseChange R z := by
  let j : B →ₐ[A] (D) := Algebra.TensorProduct.includeRight
  let L := ((Algebra.linearMap A R).comp l).liftBaseChange R
  apply integral_descent hi hs
  intro q hq
  obtain ⟨s, Q, hsq, hQ⟩ := SwanAscent.recover q (Algebra.IsIntegral.isIntegral (R := A) a)
    (fun _ : Unit ↦ j) (fun _ ↦ z) (fun _ ↦ ha)
  refine ⟨s, -l (b * aeval a Q), hsq, ?_⟩
  have hr : algebraMap A (D) s * z + j (b * aeval a Q) ∈
      (q.map (algebraMap A (D))).radical := by
    rw [map_mul, ← aeval_algHom_apply, ← show z ^ 3 = j b from hb]
    exact hQ ()
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro P ⟨hP, hPp⟩
  have : IsReduced (P.Fiber (D)) :=
    Algebra.FormallyUnramified.isReduced_of_field P.ResidueField _
  have he : q.map (algebraMap A (D)) ≤ P.map (algebraMap R (D)) := by
    rw [IsScalarTower.algebraMap_eq A R (D), ← Ideal.map_map]
    exact Ideal.map_mono hP
  have h := scalar_of_reduced P L _ (Ideal.radical_mono he hr)
  have hL (x : B) : L (j x) = i (l x) := by
    change L ((1 : R) ⊗ₜ[A] x) = _
    simp [L]
  rw [map_add, hL, IsScalarTower.algebraMap_apply A R (D), ← Algebra.smul_def, map_smul,
    smul_eq_mul] at h
  rw [map_neg, sub_neg_eq_add]
  exact h

omit [Algebra.Etale A B] in
private theorem of_coords [Module.Projective A B] (z : D)
    (h : ∀ l : B →ₗ[A] A, ∃ x : A, i x = ((Algebra.linearMap A R).comp l).liftBaseChange R z) :
    ∃ y : B, (1 : R) ⊗ₜ[A] y = z := by
  obtain ⟨n, e, l, hr⟩ := dual (A := A) (B := B)
  choose x hx using fun j ↦ h (l j)
  refine ⟨∑ j, x j • e j, ?_⟩
  rw [TensorProduct.tmul_sum, ← dual_tensor R e l hr z]
  apply Finset.sum_congr rfl
  intro j _
  rw [tmul_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one, hx]
  rfl

/-- Over a Swan base a simultaneous root in a finite étale algebra can
be descended from any injective reduced integral base change. -/
theorem descend_root [Module.Projective A B] [Algebra.IsIntegral A R] [IsReduced R]
    (hi : Function.Injective (algebraMap A R)) (hs : SwanSeminormal A)
    (z : D) (a b : B) (ha : z ^ 2 = (1 : R) ⊗ₜ[A] a) (hb : z ^ 3 = (1 : R) ⊗ₜ[A] b) :
    ∃ y : B, y ^ 2 = a ∧ y ^ 3 = b := by
  obtain ⟨y, hy⟩ := of_coords z (descend_coord hi hs z a b ha hb)
  have hinj : Function.Injective (fun x : B ↦ (1 : R) ⊗ₜ[A] x) := by
    intro x y h
    apply (TensorProduct.lid A B).symm.injective
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := B) (Algebra.linearMap A R) hi
    simpa using h
  refine ⟨y, hinj ?_, hinj ?_⟩
  · rw [← hy, Algebra.TensorProduct.tmul_pow, one_pow] at ha
    exact ha
  · rw [← hy, Algebra.TensorProduct.tmul_pow, one_pow] at hb
    exact hb

/-- Finite étale algebras over arbitrary Swan-seminormal rings are
Swan-seminormal, without assuming a Galois action. -/
theorem etale_swan (hs : SwanSeminormal A) :
    SwanSeminormal B := by
  have : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : IsReduced A := reduced_of_swan hs
  intro a b h
  obtain ⟨K, _, _, _, hi, z, hz, hz'⟩ := fibre_roots (A := A) a b h
  obtain ⟨y, _, hy, hy'⟩ := lift_integral z a b hz hz'
  have hj : Function.Injective (algebraMap A (integralClosure A K)) :=
    fun _ _ h ↦ hi (congrArg Subtype.val h)
  have : IsReduced (integralClosure A K) := by
    constructor
    rintro u ⟨n, hn⟩
    apply Subtype.ext
    exact IsReduced.eq_zero u.val ⟨n, congrArg Subtype.val hn⟩
  exact descend_root hj hs y a b hy hy'

end ScottishTwenty.Content
end
