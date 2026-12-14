module

public import TauCeti.RingTheory.Huber.Restricted.OneVariable
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.Inverse

public section
namespace ScottishThirtySeven
open TauCeti.Huber PowerSeries Filter Topology IsLocalRing

/-- Rename the one variable to identify the complete Tate algebra with
the subring of formal power series whose coefficients tend to zero. -/
theorem exists_restricted_subring (A : Type) [Field A] [UniformSpace A]
    [IsUniformAddGroup A] [NonarchimedeanRing A] [T2Space A] [CompleteSpace A] :
    ∃ B : Subring A⟦X⟧, Nonempty (restrictedMvPowerSeriesCompletion 1 A ≃+* B) ∧
      ∀ f : A⟦X⟧, f ∈ B ↔ Tendsto (fun i => coeff i f) atTop (𝓝 0) := by
  let e := MvPowerSeries.renameEquiv A finOneEquiv
  let R := restrictedMvPowerSeriesSubring 1 A
  have h (f : MvPowerSeries (Fin 1) A) :
      f ∈ R ↔ Tendsto (fun i => coeff i (e f)) atTop (𝓝 0) := by
    rw [mem_restrictedMvPowerSeriesSubring, isRestricted_iff_coeff, ← Nat.cofinite_eq_atTop]
    constructor
    · intro hf
      exact (hf.comp (Finsupp.uniqueEquiv (0 : Fin 1)).symm.injective.tendsto_cofinite).congr'
        (Filter.Eventually.of_forall fun n => (coeff_rename finOneEquiv f n).symm)
    · intro hf
      refine (hf.comp (Finsupp.uniqueEquiv (0 : Fin 1)).injective.tendsto_cofinite).congr' ?_
      filter_upwards with n
      exact (coeff_rename finOneEquiv f _).trans <|
        congrArg (fun m => MvPowerSeries.coeff m f) ((Finsupp.uniqueEquiv (0 : Fin 1)).left_inv n)
  refine ⟨R.map e.toRingEquiv.toRingHom,
    ⟨((restrictedMvPowerSeriesCompletionEquiv 1 A).trans
      (RingEquiv.subringCongr (weightedRestrictedSubring_one_weight (k:=1) (A:=A)))).trans
      e.toRingEquiv.subringMap⟩, ?_⟩
  intro f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (h g).mp hg
  · intro hf
    exact ⟨e.symm f, (h _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply _⟩

variable {A : Type} [Field A]

/-- Any map from the restricted series that sends the variable to an
element of an ideal of completeness extends to all formal series. An
injective map stays injective. -/
theorem exists_formal_extension [TopologicalSpace A] (B : Subring A⟦X⟧)
    (hB : ∀ f : A⟦X⟧, f ∈ B ↔ Tendsto (fun i => coeff i f) atTop (𝓝 0))
    {S : Type} [CommRing S] (I : Ideal S) [IsAdicComplete I S]
    (φ : B →+* S) (hφ : Function.Injective φ) (T : B) (hT : (T : A⟦X⟧) = X)
    (hI : φ T ∈ I) :
    ∃ F : A⟦X⟧ →+* S, Function.Injective F ∧ ∀ f : B, F f = φ f := by
  have hC (a : A) : C a ∈ B := by
    apply (hB _).mpr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [coeff_C, hn.ne']
  let c : A →+* B := C.codRestrict B hC
  let F := adicEval₂Hom (φ.comp c) I hI
  have hX : F X = φ T := adicEval₂Hom_X _ _ _
  have hc (a : A) : F (C a) = φ (c a) := adicEval₂Hom_C _ _ _ _
  refine ⟨F, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hn
    have hu := (isUnit_divided_by_X_pow_order hn).map F
    apply (pow_ne_zero f.order.toNat (show T ≠ 0 by
      intro h
      rw [h] at hT
      exact X_ne_zero hT.symm))
    apply hφ
    rw [map_pow, map_zero, ← hX, ← map_pow]
    apply hu.mul_left_eq_zero.mp
    rw [← map_mul, X_pow_order_mul_divXPowOrder]
    exact hf
  · intro f
    apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      let g := PowerSeries.mk fun i => coeff (i+1) f.val
      have hg : g ∈ B := by
        apply (hB _).mpr
        simp only [g, coeff_mk]
        exact ((hB _).mp f.property).comp (tendsto_add_atTop_nat 1)
      have he : f = T * (⟨g, hg⟩ : B) + c (constantCoeff f.val) := by
        apply Subtype.ext
        change f.val = (T:A⟦X⟧) * g + C (constantCoeff f.val)
        rw [hT]
        exact eq_X_mul_shift_add_const _
      rw [congrArg φ he]
      rw [congrArg F (eq_X_mul_shift_add_const f.val), map_add, map_mul, hc, hX, map_add, map_mul,
        add_sub_add_right_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul hI (ih ⟨g, hg⟩)

/-- The formal series embed over the restricted series into the completion
of the local ring at the origin. For the formal-fibre obstruction only the
embedding is needed. -/
theorem exists_formal_completion [TopologicalSpace A] (B : Subring A⟦X⟧)
    [IsNoetherianRing B]
    (hB : ∀ f : A⟦X⟧, f ∈ B ↔ Tendsto (fun i => coeff i f) atTop (𝓝 0)) :
    ∃ (m : Ideal B) (_ : m.IsPrime),
      let R := Localization.AtPrime m
      let S := AdicCompletion (maximalIdeal R) R
      ∃ F : A⟦X⟧ →+* S, Function.Injective F ∧
        ∀ f : B, F f = algebraMap R S (algebraMap B R f) := by
  let m := RingHom.ker ((constantCoeff (R:=A)).comp B.subtype)
  have hm : m.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime m
  let S := AdicCompletion (maximalIdeal R) R
  let φ : B →+* S := (algebraMap R S).comp (algebraMap B R)
  have hφ : Function.Injective φ := by
    have h : Function.Injective (algebraMap R S) := by
      exact AdicCompletion.of_injective (maximalIdeal R) R
    exact h.comp (IsLocalization.injective R m.primeCompl_le_nonZeroDivisors)
  let I := (maximalIdeal R).map (algebraMap R S)
  have : IsAdicComplete I S :=
    AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)
  have hX : (X : A⟦X⟧) ∈ B := by
    apply (hB _).mpr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    simp [coeff_X, hn.ne']
  let T : B := ⟨X, hX⟩
  have hI : φ T ∈ I :=
    Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff R m T).mpr
      (show (constantCoeff (X : A⟦X⟧)) = 0 from constantCoeff_X))
  exact ⟨m, hm, exists_formal_extension B hB I φ hφ T rfl hI⟩

end ScottishThirtySeven
