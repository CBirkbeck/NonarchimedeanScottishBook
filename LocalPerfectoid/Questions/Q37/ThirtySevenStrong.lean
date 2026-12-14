module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Basis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Strong noetherianity for the field in Problem 37

The norm on the field need only be submultiplicative. We assume that
multiplication by a nonzero square scales the norm exactly. To cut down
the dimension, we apply triangular substitution to a *square* in each
nonzero ideal. The constant term of its distinguished coefficient is
then a scalar square, by Frobenius. This gives precisely the stronger
unit property needed to run Weierstrass division over a Banach ring.
-/

@[expose] public section
namespace ScottishThirtySeven
open TauCeti TauCeti.Huber MvPowerSeries
noncomputable section

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    [CompleteSpace A] [CharP A 2]
local notation "Tate " σ:max => IsRestricted.subring (R := A) (fun _ : σ ↦ 1)
omit [NormOneClass A] in

/-- The leading coefficient found by triangular substitution is close to a
constant. If that coefficient comes from a square series, its own constant
term is a square. In this case the norm-multiplicative unit criterion only
requires the norm condition for scalar squares. -/
private theorem leading_unit {σ : Type*} (u : PowerSeries (Tate σ)) (s : ℕ)
    (hs : ∀ x : A, x ^ 2 ≠ 0 → IsNormMulUnit (x ^ 2))
    (a : A) (hclose : ‖PowerSeries.coeff s (u ^ 2) - algebraMap A (Tate σ) a‖ < ‖a‖) :
    IsNormMulUnit (PowerSeries.coeff s (u ^ 2)) := by
  let c := PowerSeries.coeff s (u ^ 2)
  let b : Tate σ →+* A := constantCoeff.comp (IsRestricted.subring _).subtype
  have hba : ‖b c - a‖ < ‖a‖ := by
    have h : b (algebraMap A (Tate σ) a) = a := by
      rw [algebraMap_isRestrictedSubring_eq_mk_C]
      exact constantCoeff_C (σ := σ) a
    have hle : ‖b (c - algebraMap A (Tate σ) a)‖ < ‖a‖ :=
      lt_of_le_of_lt (norm_constantCoeff_le (c - algebraMap A (Tate σ) a)) hclose
    rwa [map_sub, h] at hle
  have hne : b c ≠ 0 := by
    intro h
    simp [h] at hba
  have hbc : IsNormMulUnit (b c) := by
    change IsNormMulUnit (b (PowerSeries.coeff s (u ^ 2)))
    change b (PowerSeries.coeff s (u ^ 2)) ≠ 0 at hne
    rw [← PowerSeries.coeff_map, map_pow,
      ← PowerSeries.map_frobenius_expand 2 (by decide), PowerSeries.coeff_map,
      frobenius_def] at hne ⊢
    exact hs _ hne
  have ha : IsNormMulUnit a := by
    have h := IsUltrametricDist.norm_add_le_max (a - b c) (b c)
    rw [sub_add_cancel, norm_sub_rev] at h
    exact hbc.of_norm_sub_lt (by
      rw [norm_sub_rev]
      exact hba.trans_le ((le_max_iff.mp h).resolve_left hba.not_ge))
  rw [algebraMap_isRestrictedSubring_eq_mk_C] at hclose
  exact isNormMulUnit_of_norm_sub_C_lt ha hclose

/-- Each nonzero square cuts a finite quotient in one fewer variable,
up to triangular change of coordinates. -/
private theorem noetherian_mod_square {σ : Type*} [Finite σ] [IsNoetherianRing (Tate σ)]
    (hs : ∀ x : A, x ^ 2 ≠ 0 → IsNormMulUnit (x ^ 2))
    (f : Tate (Option σ)) (hf : f ^ 2 ≠ 0) :
    IsNoetherianRing (Tate (Option σ) ⧸ Ideal.span {f ^ 2}) := by
  obtain ⟨α,hα,s,a,ha,hd,hclose⟩ :=
    TauCeti.MvPowerSeries.exists_restrictedTriangularEquiv_isDistinguished (f ^ 2) hf
  let S := PowerSeries.IsRestricted.subring (R := Tate σ) 1
  let e : Tate (Option σ) ≃+* S :=
    ((TauCeti.MvPowerSeries.restrictedTriangularEquiv α hα).trans
      restrictedOptionEquiv).toRingEquiv
  have hm : TauCeti.PowerSeries.IsMulDistinguished 1 s (e (f ^ 2) : PowerSeries (Tate σ)) := by
    refine TauCeti.PowerSeries.isMulDistinguished_iff.mpr ⟨hd,?_⟩
    change ‖PowerSeries.coeff s (e (f ^ 2) : PowerSeries (Tate σ)) -
      algebraMap A (Tate σ) a‖ < ‖f ^ 2‖ at hclose
    rw [← ha, map_pow, Subring.coe_pow] at hclose
    rw [map_pow, Subring.coe_pow]
    exact leading_unit _ _ hs a hclose
  have := hm.finite_quotient zero_lt_one
  have : IsNoetherianRing (S ⧸ Ideal.span {e (f ^ 2)}) := IsNoetherianRing.of_finite (Tate σ) _
  let d : (Tate (Option σ) ⧸ Ideal.span {f ^ 2}) ≃+* (S ⧸ Ideal.span {e (f ^ 2)}) :=
    Ideal.quotientEquiv _ _ e (by simp [Ideal.map_span])
  exact isNoetherianRing_of_ringEquiv _ d.symm

private theorem noetherian_option {σ : Type*} [Finite σ] [IsNoetherianRing (Tate σ)]
    [IsDomain A] (hs : ∀ x : A, x ^ 2 ≠ 0 → IsNormMulUnit (x ^ 2)) :
    IsNoetherianRing (Tate (Option σ)) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases h : I = ⊥
  · rw [h]
    exact Submodule.fg_bot
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let J := Ideal.span {f ^ 2}
  have hJ : J ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr (I.pow_mem_of_mem hf 2 (by decide))
  have : IsNoetherianRing (Tate (Option σ) ⧸ J) := noetherian_mod_square hs f (pow_ne_zero _ hf0)
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Ideal.Quotient.mk J) (Ideal.fg_of_isNoetherianRing _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.mpr hJ]
  exact Submodule.fg_span_singleton _

/-- A field carrying a complete nonarchimedean ring norm in characteristic
two is strongly noetherian if nonzero squares scale norms exactly. -/
theorem strong_of_squared_norm_mul (hA : IsField A)
    (hs : ∀ x : A, x ^ 2 ≠ 0 → IsNormMulUnit (x ^ 2)) : IsStronglyNoetherian A := by
  have : IsDomain A := hA.isDomain
  have : IsNoetherianRing A := by
    let := hA.toField
    infer_instance
  have h (σ : Type) [Finite σ] : IsNoetherianRing (Tate σ) := by
    refine Finite.induction_empty_option (P := fun σ ↦ IsNoetherianRing (Tate σ))
      (fun {α β} e _ ↦ ?_) ?_ (fun _ ↦ noetherian_option hs) σ
    · exact isNoetherianRing_of_ringEquiv (Tate α)
        (IsRestricted.renameAlgEquiv (R := A) e fun _ ↦ 1).toRingEquiv
    · exact isNoetherianRing_of_surjective A _ (algebraMap A (Tate PEmpty))
        algebraMap_isRestrictedSubring_surjective
  refine ⟨fun n ↦ ?_⟩
  have := h (Fin n)
  exact isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv.symm

/-- A factorization of Frobenius through a normed field with a
norm-squaring reverse map supplies the scalar condition. -/
theorem strong_field (A : Type*) [NormedCommRing A] [NormOneClass A]
    [IsUltrametricDist A] [CompleteSpace A] (hA : IsField A) [CharP A 2]
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ι : K →+* A) (hc : ∀ x, ‖ι x‖ = ‖x‖ ^ 2) (ρ : A →+* K)
    (hsq : ∀ x, ι (ρ x) = x ^ 2) : IsStronglyNoetherian A := by
  refine strong_of_squared_norm_mul hA (fun x hx ↦ ?_)
  rw [← hsq] at hx ⊢
  have hn : ρ x ≠ 0 := fun e ↦ hx (by rw [e, map_zero])
  let u := Units.map ι.toMonoidHom (Units.mk0 (ρ x) hn)
  change IsNormMulUnit (u : A)
  rw [Units.isNormMulUnit_iff_norm_inv]
  change ‖ι ((ρ x)⁻¹)‖ = ‖ι (ρ x)‖⁻¹
  rw [hc, hc, norm_inv, inv_pow]

end
end ScottishThirtySeven
