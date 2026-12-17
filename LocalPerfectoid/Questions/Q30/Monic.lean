module

public import LocalPerfectoid.Questions.Q30.Disc
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DivMod

/-!
# Monic division in the disc coordinate

Transport Tau Ceti's Weierstrass division to the actual one-variable
restricted series ring. For a monic polynomial with integral coefficients
the Gauss norm of the input equals the maximum of the quotient and
remainder norms. No multiplicativity or reducedness is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc
open TauCeti.Huber TauCeti.PowerSeries Filter Topology

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

local notation "U" => restrictedMvPowerSeriesSubringOneEquiv

private theorem coeff_uni (x : Series R) (n : ℕ) :
    PowerSeries.coeff n (U x : PowerSeries R) = entry n x := by
  rw [coe_restrictedMvPowerSeriesSubringOneEquiv]
  exact (entry_rename n x).symm

private theorem gauss_uni (x : Series R) :
    PowerSeries.gaussNorm norm 1 (U x : PowerSeries R) = ‖x‖ := by
  rw [PowerSeries.gaussNorm_eq]
  simp only [coeff_uni, one_pow, mul_one]
  refine le_antisymm (ciSup_le fun i ↦ entry_bound i x) (norm_le fun i ↦ ?_)
  exact le_ciSup (f := fun i ↦ ‖entry i x‖)
    ⟨‖x‖, by rintro _ ⟨j, rfl⟩; exact entry_bound j x⟩ i

/-- A polynomial in the unit disc variable. -/
def poly : Polynomial R →+* Series R :=
  (U).symm.toRingHom.comp (polynomialToRestricted 1).toRingHom

private theorem uni_poly (P : Polynomial R) : U (poly P) = polynomialToRestricted 1 P := by
  exact (U).apply_symm_apply _

@[simp] theorem entry_poly (P : Polynomial R) (i : ℕ) : entry i (poly P) = P.coeff i := by
  rw [← coeff_uni, uni_poly, coe_polynomialToRestricted, Polynomial.coeff_coe]

/-- The two coefficient conditions for division on the unit disc. -/
structure IntegralMonic (P : Polynomial R) : Prop where
  monic : P.Monic
  bound : ∀ i, ‖P.coeff i‖ ≤ 1

namespace IntegralMonic

variable [NormOneClass R] {P : Polynomial R} (h : IntegralMonic P)

include h in
theorem norm_poly : ‖poly P‖ = 1 := by
  refine le_antisymm (norm_le fun i ↦ by rw [entry_poly]; exact h.bound i) ?_
  simpa only [entry_poly, h.monic.coeff_natDegree, norm_one] using
    entry_bound P.natDegree (poly P)

include h in
theorem distinguished : IsMulDistinguished 1 P.natDegree (U (poly P) : PowerSeries R) := by
  rw [uni_poly, coe_polynomialToRestricted]
  apply (isMulDistinguished_iff_gaussNorm_eq zero_lt_one
    (show P.IsMonicOfDegree P.natDegree from ⟨rfl, h.monic⟩)).mpr
  have e := gauss_uni (poly P)
  rw [uni_poly, coe_polynomialToRestricted, h.norm_poly] at e
  simpa using e

variable [CompleteSpace R]

/-- Restricted quotient by a monic polynomial. -/
def quot : Series R →+ Series R :=
  (U).symm.toAddMonoidHom.comp
    (((h.distinguished).weierstrassDiv zero_lt_one).toAddMonoidHom.comp (U).toAddMonoidHom)

/-- The polynomial remainder before reinsertion into the disc algebra. -/
def rem : Series R →+ Polynomial R :=
  ((h.distinguished).weierstrassMod zero_lt_one).toAddMonoidHom.comp (U).toAddMonoidHom

theorem degree_rem (f : Series R) : (h.rem f).degree < P.natDegree :=
  h.distinguished.degree_weierstrassMod_lt zero_lt_one (U f)

private theorem uni_quot (f : Series R) :
    U (h.quot f) = h.distinguished.weierstrassDiv zero_lt_one (U f) :=
  (U).apply_symm_apply _

theorem division (f : Series R) : poly P * h.quot f + poly (h.rem f) = f := by
  apply (U).injective
  rw [map_add, map_mul, uni_quot, uni_poly (h.rem f)]
  exact h.distinguished.mul_weierstrassDiv_add_weierstrassMod zero_lt_one (U f)

theorem norm_eq (f : Series R) : ‖f‖ = max ‖h.quot f‖ ‖poly (h.rem f)‖ := by
  rw [← gauss_uni f, ← gauss_uni (h.quot f), ← gauss_uni (poly (h.rem f)),
    uni_quot, uni_poly (h.rem f), coe_polynomialToRestricted]
  have e := h.distinguished.gaussNorm_eq_max zero_lt_one (U f)
  rw [gauss_uni (poly P), h.norm_poly, one_mul] at e
  exact e

theorem norm_quot_le (f : Series R) : ‖h.quot f‖ ≤ ‖f‖ :=
  (le_max_left _ _).trans_eq (h.norm_eq f).symm

theorem norm_rem_le (f : Series R) : ‖poly (h.rem f)‖ ≤ ‖f‖ :=
  (le_max_right _ _).trans_eq (h.norm_eq f).symm

theorem coeff_rem_le (f : Series R) (i : ℕ) : ‖(h.rem f).coeff i‖ ≤ ‖f‖ := by
  rw [← entry_poly]
  exact (entry_bound _ _).trans (h.norm_rem_le f)

theorem rem_vanishes (f : Series R) {i : ℕ} (hi : P.natDegree ≤ i) :
    entry i (poly (h.rem f)) = 0 := by
  rw [entry_poly]
  exact Polynomial.coeff_eq_zero_of_degree_lt
    ((h.degree_rem f).trans_le (WithBot.coe_le_coe.mpr hi))

/-- Uniqueness with a remainder specified only by the vanishing of its tail. -/
theorem unique {f q r : Series R} (hr : ∀ i, P.natDegree ≤ i → entry i r = 0)
    (he : poly P * q + r = f) : h.quot f = q ∧ poly (h.rem f) = r := by
  have eq := congrArg U ((h.division f).trans he.symm)
  simp only [map_add, map_mul] at eq
  have e := h.distinguished.eq_and_eq_of_mul_add_eq_mul_add zero_lt_one
    (U (h.quot f)).property (U q).property
    (r := (U (poly (h.rem f)) : PowerSeries R)) (r' := (U r : PowerSeries R))
    (fun i hi ↦ (coeff_uni _ i).trans (h.rem_vanishes f hi))
    (fun i hi ↦ (coeff_uni _ i).trans (hr i hi))
    (congrArg Subtype.val eq)
  exact ⟨(U).injective (Subtype.ext e.1), (U).injective (Subtype.ext e.2)⟩

theorem rem_eq_zero_iff_dvd (f : Series R) : h.rem f = 0 ↔ poly P ∣ f := by
  refine ⟨fun hr ↦ ⟨h.quot f, ?_⟩, ?_⟩
  · simpa only [hr, map_zero, add_zero] using (h.division f).symm
  rintro ⟨q, rfl⟩
  have e := (h.unique (r := 0) (q := q) (by simp) (add_zero _)).2
  ext i
  simpa using congrArg (entry i) e

/-- Reduction detects the quotient by the principal ideal. -/
theorem rem_eq_iff (f g : Series R) : h.rem f = h.rem g ↔ poly P ∣ f - g := by
  rw [← h.rem_eq_zero_iff_dvd, map_sub, sub_eq_zero]

theorem rem_poly_of_degree_lt {Q : Polynomial R} (hQ : Q.degree < P.natDegree) :
    h.rem (poly Q) = Q := by
  have hr : ∀ i, P.natDegree ≤ i → entry i (poly Q) = 0 := by
    intro i hi
    rw [entry_poly]
    exact Polynomial.coeff_eq_zero_of_degree_lt (hQ.trans_le (WithBot.coe_le_coe.mpr hi))
  have e := (h.unique (f := poly Q) (q := 0) hr (by simp)).2
  ext i
  simpa using congrArg (entry i) e

theorem rem_C_mul (a : R) (f : Series R) :
    h.rem (C a * f) = Polynomial.C a * h.rem f := by
  have hr : ∀ i, P.natDegree ≤ i → entry i (C a * poly (h.rem f)) = 0 :=
    fun i hi ↦ by rw [entry_C_mul, h.rem_vanishes f hi, mul_zero]
  have he : poly P * (C a * h.quot f) + C a * poly (h.rem f) = C a * f := by
    rw [mul_left_comm, ← mul_add, h.division]
  ext i
  simpa using congrArg (entry i) (h.unique hr he).2

theorem quot_null {ι : Type*} {F : Filter ι} {f : ι → Series R} (hf : Tendsto f F (𝓝 0)) :
    Tendsto (fun i ↦ h.quot (f i)) F (𝓝 0) :=
  squeeze_zero_norm (fun i ↦ h.norm_quot_le _) (by simpa using hf.norm)

theorem rem_null {ι : Type*} {F : Filter ι} {f : ι → Series R} (hf : Tendsto f F (𝓝 0)) :
    Tendsto (fun i ↦ poly (h.rem (f i))) F (𝓝 0) :=
  squeeze_zero_norm (fun i ↦ h.norm_rem_le _) (by simpa using hf.norm)

end IntegralMonic
end ScottishThirty.Disc
end
