module
public import LocalPerfectoid.Questions.Q20.TubeLevel
public import LocalPerfectoid.Questions.Q20.OneRoot
public import LocalPerfectoid.Questions.Q20.FlatSup
public import LocalPerfectoid.Questions.Q20.FlatPoly
public import LocalPerfectoid.Questions.Q20.PolynomialTest

/-! # Completing an integral cover and recovering the prescribed root -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

set_option maxHeartbeats 1300000


variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    {p : ℕ} [hp : Fact p.Prime] {π : R}

local notation "w" => algebraMap R D π
local notation "I" => Ideal.span {w}
local notation "B" => AdicCompletion I D

lemma vanished (a : D) (ha : ∀ k : ℕ, w^k ∣ a) : algebraMap D B a = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero,AdicCompletion.algebraMap_apply,AdicCompletion.evalₐ_of,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact ha n

theorem complete (hf : FlatAt π D) (hr : w ∈ D⁰)
    (hd : w^p ∣ (p:D)) (hb : Bijective (frobeniusModPow p hd))
    (F : R[X]) (x : D) (hx : ∀ n : ℕ, w^n ∣ aeval x F) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C), FlatAt π C ∧
      algebraMap R C π ∈ C⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R C π}) C ∧
      (∃ h : (algebraMap R C π)^p ∣ (p:C), Bijective (frobeniusModPow p h)) ∧
      ∃ y : C, aeval y F = 0 := by
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨B,_,_,hf.completion,?_,?_,?_,algebraMap D B x,?_⟩
  · exact isRegular_iff_mem_nonZeroDivisors.mp
      (isRegular_iff_mem_nonZeroDivisors.mpr hr).adicCompletion
  · rw [IsScalarTower.algebraMap_apply R D B]
    simpa only [Ideal.map_span,Set.image_singleton] using
      AdicCompletion.isAdicComplete_self I (Submodule.fg_span_singleton w)
  · rw [IsScalarTower.algebraMap_apply R D B]
    have hv : algebraMap D B w ^ p ∣ (p:B) := by
      simpa only [map_pow,map_natCast] using map_dvd (algebraMap D B) hd
    exact ⟨hv,(frobeniusModPow_adicCompletion_bijective_iff hd hv).mpr hb⟩
  · exact (aeval_algHom_apply (IsScalarTower.toAlgHom R D B) x F).trans (vanished _ hx)

end ScottishTwenty.Purity.Tube
end
