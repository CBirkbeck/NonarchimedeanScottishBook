module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationMonomial
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-!
# Base extension of arbitrary affinoids to fields

Here the ideal need not be radical. There is no characteristic hypothesis
on any of the rings. In particular the result applies to every extension
of complete perfectoid fields, including mixed characteristic.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber
local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem tft_disc (n : ℕ) :
    IsTopologicallyFiniteType (algebraMap K (Disc (Fin n) K)) := by
  rw [← restrictedMvPowerSeriesCompletionGaussEquiv_comp_algebraMap]
  apply (isStrictlyTopologicallyFiniteType_algebraMap n).isTopologicallyFiniteType.comp_isOpenQuotientMap
  exact (Homeomorph.mk restrictedMvPowerSeriesCompletionGaussEquiv.toEquiv
    continuous_restrictedMvPowerSeriesCompletionGaussEquiv
    continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm).isOpenQuotientMap

/-- Arbitrary affinoids over K and arbitrary strongly noetherian Tate
algebras A over K, with no characteristic restriction. -/
theorem problem32_noetherian (A : Type*) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [IsStronglyNoetherian A]
    [Algebra K A] [IsAdicHom (algebraMap K A)] (n : ℕ) (J : Ideal (Disc (Fin n) K)) :
    letI := quotientAdic K J
    IsSheafyRing (CompletedTensor K A (Disc (Fin n) K ⧸ J)) := by
  let _ := quotientAdic K J
  exact isSheafyRing_completedTensor_of_isStablySheafyRing_left
    isStablySheafyRing_of_isStronglyNoetherian ((tft_disc K n).quotientMk J)

/-- Problem 32 for extension to any complete valued field L, for all
ideals, including nonreduced quotients, and in arbitrary characteristic. -/
theorem problem32_field (L : Type*) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra K L] (n : ℕ) (J : Ideal (Disc (Fin n) K)) :
    letI := IsAdicHom.of_isTateRing (continuous_algebraMap K L)
    letI := quotientAdic K J
    IsSheafyRing (CompletedTensor K L (Disc (Fin n) K ⧸ J)) := by
  let _ := IsAdicHom.of_isTateRing (continuous_algebraMap K L)
  exact problem32_noetherian K L n J

end LocalPerfectoid.ScottishBook
