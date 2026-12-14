module
public import LocalPerfectoid.Questions.Q32.Desc32Transfer
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationMixed

/-!
# Sheafiness of completed tensors with quotients

The coefficient criterion is stated directly for any open quotient
presentation and applied to quotients of Tate algebras in all characteristics.
For hypersurfaces only the closed embedding property for multiplication by
the single equation is used.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor Topology

section Tensor
variable (K A : Type) {T : Type} [CommRing K] [CommRing A] [CommRing T]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
    [IsTateRing K] [Algebra K A] [Algebra K T]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    [IsStablyUniform (CompletedTensor K A T)]

theorem tensor_quotient_sheafy (J : Ideal T) [IsAdicHom (algebraMap K (T ⧸ J))]
    (h : IdealCondition J (inr K A T)) : IsSheafyRing (CompletedTensor K A (T ⧸ J)) := by
  obtain ⟨q,hq,hk⟩ := Quot32.tensor_quotient K A J
  exact quotient_sheafy_of_ideal q hq _ J hk h

theorem tensor_presentation_sheafy {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [Algebra K B] [IsAdicHom (algebraMap K B)]
    (π : T →ₐ[K] B) (hπ : IsOpenQuotientMap π)
    (h : IdealCondition (RingHom.ker π.toRingHom) (inr K A T)) :
    IsSheafyRing (CompletedTensor K A B) := by
  have ha : IsOpenQuotientMap (RingHom.id A) := .id
  have hb : IsOpenQuotientMap π.toRingHom := hπ
  have hi : (RingHom.id A).comp (algebraMap K A) = algebraMap K A := rfl
  have hj : π.toRingHom.comp (algebraMap K T) = algebraMap K B := RingHom.ext π.commutes
  apply quotient_sheafy_of_ideal _ (isOpenQuotientMap_map hi hj ha hb) _ _ _ h
  have h0 : RingHom.ker (RingHom.id A) = ⊥ :=
    Ideal.ext fun x => RingHom.mem_ker.trans Ideal.mem_bot.symm
  rw [ker_map hi hj ha hb, h0, Ideal.map_bot, bot_sup_eq]

end Tensor

local notation:max "Disc" n:max K:max =>
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1)

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

include p

theorem gauss_quotient (n : ℕ) (J : Ideal (Disc n K)) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
    IdealCondition J (inr K A (Disc n K)) → IsSheafyRing (CompletedTensor K A (Disc n K ⧸ J)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
  have _ := (problem32_gauss_all (A := A) K p n).1
  exact tensor_quotient_sheafy K A J

theorem gauss_principal (n : ℕ) (a : Disc n K) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K (Ideal.span {a})
    PrincipalCondition a (inr K A (Disc n K)) →
      IsSheafyRing (CompletedTensor K A (Disc n K ⧸ Ideal.span {a})) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K (Ideal.span {a})
  intro h
  exact gauss_quotient K A p n _ h.ideal

/-- An open quotient presentation suffices, so the target can have an
arbitrary topological ring model for the affinoid algebra. -/
theorem gauss_presentation {B : Type} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [Algebra K B] [IsAdicHom (algebraMap K B)]
    (n : ℕ) (π : Disc n K →ₐ[K] B) (hπ : IsOpenQuotientMap π) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    IdealCondition (RingHom.ker π.toRingHom) (inr K A (Disc n K)) →
      IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  have _ := (problem32_gauss_all (A := A) K p n).1
  exact tensor_presentation_sheafy K A π hπ

end LocalPerfectoid.ScottishBook.Desc32
