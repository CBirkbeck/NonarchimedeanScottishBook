module
public import LocalPerfectoid.Questions.Q20.TwentyDescentCover
public import Mathlib.RingTheory.Invariant.Basic
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Simultaneous integral evaluation for an equation split over a cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open Polynomial

variable {A B P ι : Type} [CommRing A] [CommRing B] [CommRing P] [Algebra A P] [Algebra A B]
    [Fintype ι] (b : B) (x : ι → P) (F : A[X]) (hb : aeval b F = 0)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i)))

include hx hb in
lemma eval_lift [Algebra.IsIntegral A P] (hi : Function.Injective (algebraMap A P))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : B →+* L) :
    ∃ e : (ι → P) →+* L, (∀ a : A, e (fun _ ↦ algebraMap A P a) = ψ (algebraMap A B a)) ∧
       e x = ψ b := by
  obtain ⟨χ, hχ⟩ := (algebraMap A P).exists_ringHom_comp_eq_of_isIntegral
    (ψ.comp (algebraMap A B)) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have h : (∏ i, (ψ b - χ (x i))) = 0 := by
    have he := congrArg ψ hb
    rw [aeval_def, hom_eval₂, ← hχ, ← eval₂_map, hx, map_zero] at he
    change (eval₂RingHom χ (ψ b)) _ = 0 at he
    rw [_root_.map_prod] at he
    change (∏ i, eval₂ χ (ψ b) (X - C (x i))) = 0 at he
    simpa only [eval₂_sub, eval₂_X, eval₂_C] using he
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨χ.comp (Pi.evalRingHom _ i), fun a ↦ DFunLike.congr_fun hχ a, (sub_eq_zero.mp hi).symm⟩

include hx hb in
theorem evaluation [IsReduced B] [Algebra.IsIntegral A P]
    (hi : Function.Injective (algebraMap A P)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : IsReduced R) (_ : Algebra.IsIntegral B R),
      Function.Injective (algebraMap B R) ∧
      ∃ e : (ι → P) →+* R, (∀ a : A, e (fun _ ↦ algebraMap A P a) =
        algebraMap B R (algebraMap A B a)) ∧ e x = algebraMap B R b := by
  let L (q : PrimeSpectrum B) := AlgebraicClosure q.asIdeal.ResidueField
  let ψ (q : PrimeSpectrum B) := (algebraMap q.asIdeal.ResidueField (L q)).comp
    (algebraMap B q.asIdeal.ResidueField)
  choose e he he' using fun q ↦ eval_lift b x F hb hx hi (ψ q)
  let T := ∀ q : PrimeSpectrum B, L q
  let j : B →+* T := RingHom.pi ψ
  let := j.toAlgebra
  let g : (ι → P) →+* T := RingHom.pi e
  let R := integralClosure B T
  have hbase : g.comp ((algebraMap P (ι → P)).comp (algebraMap A P)) =
      j.comp (algebraMap A B) := RingHom.ext fun a ↦ funext fun q ↦ he q a
  have hmem (a : ι → P) : g a ∈ R := by
    have h : ((algebraMap P (ι → P)).comp (algebraMap A P)).IsIntegral :=
      RingHom.IsIntegral.trans _ _ (fun _ ↦ Algebra.IsIntegral.isIntegral _)
      (IsIntegral.of_finite P)
    have h' := (h a).map g
    rw [hbase] at h'
    exact RingHom.IsIntegralElem.of_comp h'
  have hinj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_bot_iff.mp
    rw [← show nilradical B = ⊥ from nilradical_eq_zero B, nilradical_eq_sInf]
    intro a ha
    apply Ideal.mem_sInf.mpr
    intro q hq
    have : q.IsPrime := hq
    let t : PrimeSpectrum B := ⟨q, hq⟩
    have h : ψ t a = 0 := congrFun (RingHom.mem_ker.mp ha) t
    exact Ideal.algebraMap_residueField_eq_zero.mp
      ((algebraMap q.ResidueField (L t)).injective (h.trans (map_zero _).symm))
  have : IsReduced R := isReduced_of_injective R.val Subtype.val_injective
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ h ↦
    hinj (congrArg Subtype.val h), g.codRestrict R hmem, ?_, ?_⟩
  · exact fun a ↦ Subtype.ext (DFunLike.congr_fun hbase a)
  · exact Subtype.ext (funext he')

end ScottishTwenty.Descent
end
