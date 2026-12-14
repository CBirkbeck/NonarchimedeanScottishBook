module

public import LocalPerfectoid.Questions.Q32.IndIdeals32

/-!
# Problem 32 of the Nonarchimedean Scottish Book

The completed tensor product of a perfectoid algebra and an affinoid
algebra over a perfectoid field is sheafy. The proof applies to every ideal
in every finite-dimensional polydisc presentation.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open Desc32 Ind32

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A]

include p hA
set_option maxHeartbeats 1500000

/-- All iterated rational charts of the relative polydisc are flat over
the coefficient Tate algebra, and all extended coefficient ideals are closed. -/
theorem problem32_charts (n : ℕ) (J : Ideal (Disc K (Fin n))) :
    letI := IsAdicHom.of_isTateRing hA
    letI := gaussDiscAdic K n
    Good J (inr K A (Disc K (Fin n))) := by
  let _ := IsAdicHom.of_isTateRing hA
  let _ := gaussDiscAdic K n
  have _ := stable_tensor (K := K) A p n
  intro D _ _ _ _ t ht
  exact good_all _ (ideals p _ _ (lift_tensor A p n)) J ht

/-- The quotient formulation, for arbitrary ideals. -/
theorem problem32_quotient (n : ℕ) (J : Ideal (Disc K (Fin n))) :
    letI := IsAdicHom.of_isTateRing hA
    letI := gaussDiscAdic K n
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
    IsSheafyRing (CompletedTensor K A (Disc K (Fin n) ⧸ J)) := by
  let _ := IsAdicHom.of_isTateRing hA
  let _ := gaussDiscAdic K n
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
  have _ := stable_tensor (K := K) A p n
  exact tensor_quotient_sheafy K A J (Good.ideal (problem32_charts K A hA p n J))

/-- A topological presentation of the second factor suffices. -/
theorem problem32_presentation {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [Algebra K B] [IsAdicHom (algebraMap K B)]
    (n : ℕ) (π : Disc K (Fin n) →ₐ[K] B) (hπ : IsOpenQuotientMap π) :
    letI := IsAdicHom.of_isTateRing hA
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := IsAdicHom.of_isTateRing hA
  let _ := gaussDiscAdic K n
  have _ := stable_tensor (K := K) A p n
  exact tensor_presentation_sheafy K A π hπ (Good.ideal (problem32_charts K A hA p n _))

/-- Problem 32. Sheafiness for every affinoid algebra over the perfectoid field. -/
theorem problem32 {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] (hB : IsAffinoidAlgebra K B) :
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) :=
  by
    let _ := IsAdicHom.of_isTateRing hA
    have _ := IsTateRing.of_normedAlgebra K B
    let _ := tensorDiscAdic K B
    obtain ⟨n,π,hπ⟩ := (isAffinoidAlgebra_iff K B).mp hB
    have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
      (c := fun _ : Fin n => 1)
    exact problem32_presentation K A hA p n π (hB.isOpenQuotientMap π hπ)

end LocalPerfectoid.ScottishBook
