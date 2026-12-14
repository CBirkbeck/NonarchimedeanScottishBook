module

public import LocalPerfectoid.Questions.Q17.OtherContraction
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Huber.NoetherianType.Tate
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Negative answer to Problem 17 in the strongly noetherian case

With integer exponents, the norm takes discrete values and the unit ball
modulo the series variable is a quotient of the coefficient ring. Completeness
then lifts noetherianness from the residue ring. The example uses a discrete
valuation ring of coefficients, namely the power series ring over the rationals.
-/

@[expose] public section
namespace LocalPerfectoid.Maximal
noncomputable section
open TauCeti.Huber
set_option maxHeartbeats 900000

variable {C : Type} [CommRing C] [IsDomain C]

lemma w_int (i : ℤ) : Weight.w i = (i : ℝ) := rfl

lemma coeff_pb (a : C) : IsPowerBounded (scalar ℤ a) := by
  apply IsPowerBounded.of_norm_le_one
  by_cases ha : a = 0
  · simp [ha]
  exact (norm_scalar ha).le

def coeffMap : C →+* powerBoundedSubring (Series ℤ C) :=
  (scalar ℤ).codRestrict _ (fun a => mem_powerBoundedSubring.mpr (coeff_pb a))

lemma var_pu : IsPseudoUniformizer (X (1 : ℤ) (1 : C)) := by
  apply IsPseudoUniformizer.of_norm_lt_one (X_unit _)
  rw [norm_X one_ne_zero,w_int,Int.cast_one,Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr one_pos

def seriesVar : powerBoundedSubring (Series ℤ C) :=
  ⟨X 1 1,mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
    var_pu.isTopologicallyNilpotent)⟩

lemma small_dvd (x : powerBoundedSubring (Series ℤ C)) (hx : ‖x.val‖ < 1) :
    seriesVar ∣ x := by
  by_cases hz : x.val = 0
  · rw [show x = 0 from Subtype.ext hz]
    exact dvd_zero _
  obtain ⟨i,_,_,he,-⟩ := leading hz
  rw [he,Real.exp_lt_one_iff,neg_lt_zero,w_int] at hx
  have hi : 1 ≤ i := Int.add_one_le_of_lt (Int.cast_pos.mp hx)
  have hb : IsPowerBounded (X (-1 : ℤ) (1 : C) * x.val) := by
    apply IsPowerBounded.of_norm_le_one
    rw [norm_mul,norm_X one_ne_zero,he,← Real.exp_add,Real.exp_le_one_iff,w_int,w_int,
      Int.cast_neg,Int.cast_one,neg_neg,← sub_eq_add_neg,sub_nonpos]
    exact_mod_cast hi
  refine ⟨⟨_,mem_powerBoundedSubring.mpr hb⟩,Subtype.ext ?_⟩
  change x.val = X (1 : ℤ) (1 : C) * (X (-1) 1 * x.val)
  rw [← mul_assoc,X_mul,add_neg_cancel,one_mul,X_one,one_mul]

lemma residue_surjective :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {seriesVar (C := C)})).comp (coeffMap (C := C))) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : ‖y.val‖ ≤ 1 :=
    ((var_pu (C := C)).isPowerBounded_iff_norm_le_one pmul).mp (mem_powerBoundedSubring.mp y.property)
  obtain ⟨a, ha⟩ : ∃ a : C, ‖y.val - scalar ℤ a‖ < 1 := by
    rcases hy.eq_or_lt with h|h
    · obtain ⟨a,_,ha⟩ := norm_eq_one_leading h
      exact ⟨a,ha⟩
    exact ⟨0,by simpa using h⟩
  exact ⟨a,(Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (small_dvd (y - coeffMap a) ha))).symm⟩

theorem strong [IsNoetherianRing C] : IsStronglyNoetherian (Series ℤ C) := by
  let R := powerBoundedSubring (Series ℤ C)
  let t : R := seriesVar
  let I : Ideal R := Ideal.span {t}
  have : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective C _ _ (residue_surjective (C := C))
  have : IsAdicComplete I R := IsUniform.isAdicComplete_span_singleton t var_pu
  have hR : IsNoetherianRing R :=
    Ideal.isNoetherianRing_of_isAdicComplete I (Submodule.fg_span_singleton t)
  obtain ⟨P,hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp
    (uniform (Γ := ℤ) (C := C))
  have : IsNoetherianRing P.ringOfDefinition := by rw [hP]; exact hR
  exact P.isStronglyNoetherian

theorem fails_dvr (C : Type) [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] :
    FailedContraction (Series ℤ C) := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible C
  apply fails ℤ ht.ne_zero ht.not_isUnit
  intro a ha
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha ht
  exact ⟨n,hn.dvd⟩

/-- **Scottish Book 17, strongly noetherian variant.** A complete ultrametric
Tate domain with multiplicative norm, strongly noetherian, whose rational
localization has a maximal ideal contracting to the nonmaximal zero ideal. -/
theorem problem17_stronglyNoetherian :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : IsStronglyNoetherian A), FailedContraction A :=
  ⟨Series ℤ (PowerSeries ℚ),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,strong,fails_dvr _⟩

end
end LocalPerfectoid.Maximal
