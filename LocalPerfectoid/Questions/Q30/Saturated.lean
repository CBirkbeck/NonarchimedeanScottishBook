module

public import LocalPerfectoid.Questions.Q30.SupportX
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Saturation of the horizontal ring

At every threshold the coefficient equations express the vanishing of a
derivation into a formal series domain. Restriction of a nonzero factor
is injective on products, even when the factor vanishes on the zero section.
Consequently the horizontal subring reflects divisibility, and integral
closedness descends from the ambient annulus with one disc variable.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Deformation

section Formal
open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]

/-- Cancel a nonzero horizontal series from the coefficient recurrence. -/
theorem along_cancel (e : R →+* S) (v d : R →+ S)
    (hv : ∀ x y, v (x * y) = e x * v y + v x * e y)
    (hd : ∀ x y, d (x * y) = e x * d y + d x * e y)
    (z : S) (a b c : ℕ → R)
    (hc : ∀ n, c n = ∑ i ∈ Finset.antidiagonal n, a i.1 * b i.2)
    (hne : translate e.toAddMonoidHom a ≠ 0)
    (ha : Along v d z a) (hab : Along v d z c) : Along v d z b := by
  rw [along_iff] at ha hab ⊢
  rw [translate_mul e v hv a b c hc, translate_mul e d hd a b c hc, ha,
    mul_add, add_mul] at hab
  apply mul_left_cancel₀ hne
  apply add_right_cancel (b := C z * translate d a * X * translate e.toAddMonoidHom b)
  rw [hab]
  congr 1 <;> ac_rfl

end Formal

open Annulus Radii Disc

variable {F : Type} [Field F]

theorem translate_ne_zero (i : ℕ) {x : ambient F} (hx : x ≠ 0) :
    translate (restrictS i).toAddMonoidHom (fun n ↦ entry n x) ≠ 0 := by
  intro h
  apply hx
  apply Disc.ext
  intro n
  apply ev_inj (a_lt_s i).le (s_lt_b i).le
  have hn := congrArg (PowerSeries.coeff n) h
  rw [translate, PowerSeries.coeff_mk, map_zero] at hn
  rw [map_zero, map_zero]
  exact hn

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

/-- Any ambient quotient by a nonzero horizontal factor is horizontal
if its numerator is horizontal. -/
theorem saturated {x y : ambient F} (hne : x ≠ 0)
    (hx : x ∈ horizontal w hw) (hxy : x * y ∈ horizontal w hw) :
    y ∈ horizontal w hw := by
  intro i
  let : NontriviallyNormedField (Fibre F (s i)) := field (irrational_s i)
  have h := along_cancel (restrictS i) (partialS i) (act w hw i)
    (derive_rule _ _ _ _) (derive_rule _ _ _ _) (restrictS i π)
    (fun n ↦ entry n x) (fun n ↦ entry n y) _ (fun n ↦ entry_mul n x y)
    (translate_ne_zero i hne) (hx i).2 (hxy i).2
  exact ⟨(partialB_zero_iff i _).mpr h.1, h⟩

theorem dvd_iff_ambient (x y : Ring w hw) : x ∣ y ↔ x.val ∣ y.val := by
  refine ⟨map_dvd (horizontal w hw).subtype, ?_⟩
  rintro ⟨z, hz⟩
  by_cases hx : x.val = 0
  · rw [hx, zero_mul] at hz
    exact (show y = 0 from Subtype.ext hz) ▸ dvd_zero x
  exact ⟨⟨z, saturated w hw hx x.property (hz ▸ y.property)⟩, Subtype.ext hz⟩

theorem comap_span_singleton (x : Ring w hw) :
    Ideal.comap (horizontal w hw).subtype (Ideal.span {x.val}) = Ideal.span {x} := by
  ext y
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact (dvd_iff_ambient w hw x y).symm

/-- Every principal quotient embeds into the corresponding ordinary quotient. -/
theorem quotientMap_injective (x : Ring w hw) :
    Function.Injective (Ideal.quotientMap (Ideal.span {x.val}) (horizontal w hw).subtype
      (comap_span_singleton w hw x).ge) :=
  Ideal.quotientMap_injective' (comap_span_singleton w hw x).le

theorem isUnit_iff_ambient (x : Ring w hw) : IsUnit x ↔ IsUnit x.val := by
  rw [isUnit_iff_dvd_one, isUnit_iff_dvd_one, dvd_iff_ambient]
  rfl

private theorem integralClosed_of_reflects_dvd {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed S] (f : R →+* S)
    (hf : Function.Injective f) (hd : ∀ a b, f a ∣ f b → a ∣ b) : IsIntegrallyClosed R := by
  have inj : Function.Injective ((algebraMap S (FractionRing S)).comp f) :=
    (IsFractionRing.injective S _).comp hf
  let g : FractionRing R →+* FractionRing S := IsFractionRing.lift inj
  have hg (x : R) : g (algebraMap R (FractionRing R) x) = algebraMap S (FractionRing S) (f x) :=
    IsFractionRing.lift_algebraMap inj x
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro z hz
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hz.map_of_comp_eq f g (RingHom.ext fun x ↦ (hg x).symm))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z
  change z * algebraMap R (FractionRing R) b.val = algebraMap R (FractionRing R) a at hab
  have h := congrArg g hab
  rw [map_mul, hg, hg, ← ht, ← map_mul] at h
  obtain ⟨r, hr⟩ := hd b.val a
    ⟨t, by rw [mul_comm]; exact IsFractionRing.injective S _ h.symm⟩
  exact ⟨r, (IsLocalization.map_units (FractionRing R) b).mul_right_cancel
    (by rw [hab, hr, map_mul, mul_comm])⟩

/-- Normality of the ordinary annulus with a disc variable implies normality
of the horizontal ring, independently of the choice of bounded weights. -/
theorem isIntegrallyClosed_of_ambient [IsIntegrallyClosed (ambient F)] :
    IsIntegrallyClosed (Ring w hw) := by
  let : NontriviallyNormedField (Fibre F b) := field irrational_b
  let : IsDomain (Base F) := Function.Injective.isDomain restrictB (ev_inj a_le_b le_rfl)
  exact integralClosed_of_reflects_dvd (horizontal w hw).subtype Subtype.val_injective
    (fun x y ↦ (dvd_iff_ambient w hw x y).mpr)

end ScottishThirty.Deformation
end
