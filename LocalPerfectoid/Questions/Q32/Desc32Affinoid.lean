module

public import LocalPerfectoid.Questions.Q32.Desc32Principal
public import TauCeti.RingTheory.Affinoid.QuotientNorm

/-!
# Intrinsic affinoid presentations for Problem 32

For Banach affinoid coefficients, algebraic surjectivity of a presentation
already implies that it is an open quotient. The results below use the given
Banach topology on the target.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open Desc32

local notation:max "Disc" n:max K:max =>
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1)

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] (hB : IsAffinoidAlgebra K B)

include p hB

theorem problem32_affinoid_hypersurface (n : ℕ) (π : Disc n K →ₐ[K] B)
    (hπ : Function.Surjective π) (h : (RingHom.ker π.toRingHom).IsPrincipal) :
    letI := tensorDiscAdic K A
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  have _ := IsTateRing.of_normedAlgebra K B
  let _ := tensorDiscAdic K B
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Fin n => 1)
  exact problem32_hypersurface_presentation K A p n π (hB.isOpenQuotientMap π hπ) h

theorem problem32_affinoid_one_variable (π : Disc 1 K →ₐ[K] B) (hπ : Function.Surjective π) :
    letI := tensorDiscAdic K A
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) := by
  have _ := one_principal K
  exact problem32_affinoid_hypersurface K A p hB 1 π hπ (IsPrincipalIdealRing.principal _)

/-- The general affinoid problem reduces to two module-theoretic conditions
for extended ideals on rational charts of relative polydiscs. -/
theorem Desc32.affinoid_of_good
    (h : ∀ (n : ℕ) (J : Ideal (Disc n K)),
      letI := tensorDiscAdic K A
      letI := gaussDiscAdic K n
      Good J (inr K A (Disc n K))) :
    letI := tensorDiscAdic K A
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  have _ := IsTateRing.of_normedAlgebra K B
  let _ := tensorDiscAdic K B
  obtain ⟨n,π,hπ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  let _ := gaussDiscAdic K n
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Fin n => 1)
  exact gauss_presentation K A p n π (hB.isOpenQuotientMap π hπ) (Good.ideal (h n _))

end LocalPerfectoid.ScottishBook
