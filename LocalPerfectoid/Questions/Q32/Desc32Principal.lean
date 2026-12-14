module

public import LocalPerfectoid.Questions.Q32.Desc32
public import LocalPerfectoid.Questions.Q32.Taylor32Disc
public import TauCeti.RingTheory.Huber.Restricted.Noetherian
import Mathlib.RingTheory.Flat.Tensor

/-!
# Problem 32 for analytic hypersurfaces and the one-variable case

The equation may have multiplicities or vanish identically. The completed
tensor product is the Huber completed tensor product. Both explicit quotients
and open quotient presentations of topological algebras are treated.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor Topology

namespace Desc32

theorem ideal_bot {T U : Type} [CommRing T] [CommRing U] [UniformSpace U]
    [IsTopologicalRing U] [IsTateRing U] [T2Space U] (t₀ : T →+* U) :
    IdealCondition ⊥ t₀ := by
  intro C _ _ _ _ t ht
  have _ := ht.hausdorff
  let _ := t.toAlgebra
  constructor
  · rw [Ideal.map_bot, Submodule.bot_coe]
    exact isClosed_singleton
  · exact Function.injective_of_subsingleton _

theorem good_all {T U : Type} [CommRing T] [CommRing U] [UniformSpace U]
    [IsTopologicalRing U] [IsTateRing U] (t₀ : T →+* U)
    (h : ∀ J, IdealCondition J t₀) (J : Ideal T) : Good J t₀ := by
  intro C _ _ _ _ t ht
  let _ := t.toAlgebra
  exact ⟨(h J ht).1, Module.Flat.iff_rTensor_injective'.mpr fun I => (h I ht).2⟩

end Desc32

open Desc32
local notation:max "Disc" n:max K:max =>
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1)

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

theorem Desc32.one_principal : IsPrincipalIdealRing (Disc 1 K) := by
  have _ := isPrincipalIdealRing_restrictedMvPowerSeriesCompletion_one (K := K)
  exact IsPrincipalIdealRing.of_surjective _
    (restrictedMvPowerSeriesCompletionGaussEquiv (n := 1) (R := K)).surjective

include p

theorem Desc32.hypersurface (n : ℕ) (J : Ideal (Disc n K)) (hJ : J.IsPrincipal) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    IdealCondition J (inr K A (Disc n K)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  obtain ⟨a,ha⟩ := hJ.principal
  change J = Ideal.span {a} at ha
  change IdealCondition J (inr K A (Disc n K))
  rw [ha]
  by_cases h : a = (0 : Disc n K)
  · subst a
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact ideal_bot (inr K A (Disc n K))
  apply PrincipalCondition.ideal
  intro C _ _ _ _ t ht
  exact Taylor32.principal_disc K A p n a h ht

/-- The one-variable Tate algebra maps flatly into every iterated rational
chart of the completed tensor. All extended ideals are closed. -/
theorem Desc32.one_variable (J : Ideal (Disc 1 K)) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K 1
    Good J (inr K A (Disc 1 K)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K 1
  have _ := one_principal K
  change Good J (inr K A (Disc 1 K))
  refine good_all (inr K A (Disc 1 K)) ?_ J
  intro I C _ _ _ _ t ht
  exact hypersurface K A p 1 I (IsPrincipalIdealRing.principal I) ht

/-- Problem 32 for any analytic hypersurface, including nonreduced ones. -/
theorem problem32_hypersurface (n : ℕ) (a : Disc n K) :
    letI := tensorDiscAdic K A
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K (Ideal.span {a})
    IsSheafyRing (CompletedTensor K A (Disc n K ⧸ Ideal.span {a})) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K (Ideal.span {a})
  exact gauss_quotient K A p n _ (hypersurface K A p n _ ⟨a,rfl⟩)

/-- Problem 32 for every quotient of the closed unit disc. -/
theorem problem32_one_variable (J : Ideal (Disc 1 K)) :
    letI := tensorDiscAdic K A
    letI := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
    IsSheafyRing (CompletedTensor K A (Disc 1 K ⧸ J)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K 1
  let _ := TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient K J
  exact gauss_quotient K A p 1 J (Good.ideal (one_variable K A p J))

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [Algebra K B] [IsAdicHom (algebraMap K B)]

theorem problem32_hypersurface_presentation (n : ℕ) (π : Disc n K →ₐ[K] B)
    (hπ : IsOpenQuotientMap π) (h : (RingHom.ker π.toRingHom).IsPrincipal) :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  exact gauss_presentation K A p n π hπ (hypersurface K A p n _ h)

theorem problem32_one_variable_presentation (π : Disc 1 K →ₐ[K] B)
    (hπ : IsOpenQuotientMap π) :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K 1
  exact gauss_presentation K A p 1 π hπ (Good.ideal (one_variable K A p _))

end LocalPerfectoid.ScottishBook
