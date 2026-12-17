module
public import LocalPerfectoid.Questions.Q20.PrimeSplit

/-! # Generators and Frobenius after cyclotomic base change -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ)
local notation "E" => Ext p A
local notation "D" => Ext p B
local notation "j" => algebraMap B (D)

abbrev baseAlgebra : Algebra (E) (D) := (changeBase p (algebraMap A B)).toAlgebra
attribute [local instance] baseAlgebra

theorem baseTower : IsScalarTower A (E) (D) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [IsScalarTower.algebraMap_apply A B (D)]
  exact (change_coeff p _ a).symm

theorem baseGenerator (b : B) (h : Surjective (aeval (R := A) b)) :
    Surjective (aeval (R := E) (j b)) := by
  let := baseTower (A := A) (B := B) p
  let T := (aeval (R := E) (j b)).range
  have hc (x : B) : j x ∈ T := by
    obtain ⟨P, rfl⟩ := h x
    refine ⟨P.map (algebraMap A (E)), ?_⟩
    change aeval (R := E) (j b) (P.map (algebraMap A (E))) = j (aeval b P)
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  have hx : root p B ∈ T := by
    have he : algebraMap (E) (D) (root p A) = root p B := by
      change changeBase p (algebraMap A B) _ = _
      rw [changeBase, AdjoinRoot.map_root]
    rw [← he]; exact T.algebraMap_mem _
  intro x
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  change AdjoinRoot.mk _ P ∈ T
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact T.add_mem hP hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact T.mul_mem (hc a) (T.pow_mem hx n)

variable [Fact p.Prime] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [Algebra.IsIntegral A B] [Nontrivial B]

theorem descend_completion (hu : IsUnit (p : A)) (h : ∀ x : plus A (D),
    ∃ y : plus A (D), (p : plus A (D)) ∣ x - y ^ p)
    (w v : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))
    (hv : IsPseudoUniformizer (v : A)) (hd : v ^ p ∣ (p : powerBoundedSubring A)) :
    PerfectoidCompletion B w p hw := by
  apply completion_of_surjective B w hw _ hv hd
  have hu' : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  intro x
  obtain ⟨y, hy⟩ := descend hu' h x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using
    map_dvd (algebraMap (powerBoundedSubring A) (plus A B)) hd

end ScottishTwenty.Cyclo
end
