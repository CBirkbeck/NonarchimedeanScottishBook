module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationDisc
public import TauCeti.RingTheory.Huber.TensorProduct.Restricted.Basic
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.TensorProduct.Symmetry

/-!
# Completed tensor products with polydiscs

The sheaf property here is Tau Ceti's full Huber ring predicate on
the completed tensor product itself. No comparison is assumed.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook

open TauCeti.Huber TauCeti.Perfectoid UniformSpace

universe u
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
  (A : Type u) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
  [IsTateRing A] [NormedAlgebra K A]

omit [CompleteSpace A] in
theorem tensorDiscAdic : IsAdicHom (algebraMap K A) :=
  IsAdicHom.of_isTateRing (continuous_algebraMap K A)

/-- Problem 32 for a Tate algebra in any finite number of variables,
when the perfectoid algebra is of characteristic p. -/
theorem problem32_polydisc (p : ℕ) [Fact p.Prime] [CharP A p] [IsPerfectoidTateRing p A]
    (n : ℕ) :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A (restrictedMvPowerSeriesCompletion n K)) := by
  let _ := tensorDiscAdic K A
  let _ := disc_isTateRing (A := A) (Fin n)
  have hS : IsSheafyRing (restrictedMvPowerSeriesCompletion n A) :=
    (isSheafyRing_iff_of_ringEquiv restrictedMvPowerSeriesCompletionGaussEquiv
      continuous_restrictedMvPowerSeriesCompletionGaussEquiv
      continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm).mpr
        (problem32_disc (A := A) (Fin n) p).2
  apply (isSheafyRing_iff_of_ringEquiv (CompletedTensor.comm K A _)
    (CompletedTensor.continuous_comm _ _ _) (by
      rw [CompletedTensor.comm_symm]
      exact CompletedTensor.continuous_comm _ _ _)).mpr
  let T : Fin n → Set K := fun _ => {1}
  have hT : IsWeightFamily T := isWeightFamily_one_weight
  apply (isSheafyRing_iff_of_ringEquiv (CompletedTensor.weightedRestrictedEquiv A hT)
    (CompletedTensor.continuous_weightedRestrictedEquiv _ _)
    (CompletedTensor.continuous_weightedRestrictedEquiv_symm _ _)).mpr
  have he : (fun i => algebraMap K A '' T i) = (fun _ : Fin n => ({1} : Set A)) := by
    ext; simp [T]
  suffices ∀ (U : Fin n → Set A) (hU : IsWeightFamily U),
      U = (fun _ : Fin n => ({1} : Set A)) →
      IsSheafyRing (Completion (weightedRestrictedSubring U hU)) from this _ _ he
  rintro _ _ rfl
  exact hS

end LocalPerfectoid.ScottishBook
