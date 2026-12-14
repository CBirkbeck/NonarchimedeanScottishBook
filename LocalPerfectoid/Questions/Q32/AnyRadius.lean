module
public import LocalPerfectoid.Questions.Q32.TensorRetraction

/-! # Problem 32 for Banach quotients at arbitrary positive real polyradii -/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open ScottishThirtyTwo.Laurent ScottishBook.Question02.Graph
open Desc32 Ind32

private theorem zero_sheafy (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] (h : (0 : R) = 1) : IsSheafyRing R := by
  have : IsStablyUniform R := by
    constructor
    intro P T t ht
    let S := Localization.Away t
    let hd := P.hasDenominatorPower_of_isOpen_span T t S ht
    let _ := P.locUniformSpace T t S hd
    have _ := P.isUniformAddGroup_locUniformSpace T t S hd
    have _ := P.isTopologicalRing_locUniformSpace T t S hd
    have _ := P.isHuberRing_locUniformSpace T t S hd
    have : Subsingleton S := subsingleton_of_zero_eq_one (by
      simpa using congrArg (algebraMap R S) h)
    apply isUniform_completion_iff.mpr
    exact isUniform_iff.mpr (isBounded_singleton_zero.subset fun x _ ↦ Subsingleton.elim x 0)
  exact isSheafyRing_of_isStablyUniform

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4000000 in
/-- Continuous Banach presentations at arbitrary positive real radii. The
kernel is unrestricted. In particular B need not be reduced. There is no norm among the hypotheses on A. -/
theorem problem32_any_radius
    (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (π : _root_.MvPowerSeries.IsRestricted.subring (R := K) r →ₐ[K] B)
    (hc : Continuous π) (hs : Function.Surjective π) :
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) := by
  let := IsAdicHom.of_isTateRing hA
  let := IsTateRing.of_normedAlgebra K B
  let := tensorDiscAdic K B
  rcases subsingleton_or_nontrivial A with h|h
  · apply zero_sheafy
    simpa using congrArg (inl K A B) (Subsingleton.elim (0:A) 1)
  obtain ⟨d,u,hu,hd⟩ := chooseGauge (algebraMap K A) hA
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := spectralModel d
  have := ultra_spectral d
  have : NormOneClass A := ⟨spectralSeminorm_one d⟩
  let : NormedAlgebra K A :=
    { ‹Algebra K A› with
      norm_smul_le := fun a x ↦ by
        rw [Algebra.smul_def]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (spectral_bound _ hA d u hu hd a) (norm_nonneg x)) }
  obtain ⟨I,hI⟩ := (valueSpace K).exists_isCompl
  let := field hI.disjoint
  let := over hI.disjoint A
  let := over hI.disjoint B
  let := IsTateRing.of_normedAlgebra (Series K I) (Series A I)
  have : IsPerfectoidField p (Series K I) := by
    apply isPerfectoidField_iff_isPerfectoidTateRing.mpr
    exact perfect K p (A := K) (fun x n _ ↦ norm_pow x n) I
  have : IsPerfectoidTateRing p (Series A I) := perfect K p (pow_spectral d) I
  exact problem32_split_descent (Series K I) (Series A I) (continuous_algebraMap _ _)
    p (CompletedTensor K A B) (strict_quotient r hI π hc hs)
    (retract (A := A) (B := B) hI.disjoint)

end LocalPerfectoid.ScottishBook
end
