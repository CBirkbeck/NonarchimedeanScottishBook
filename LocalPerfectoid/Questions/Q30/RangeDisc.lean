module

public import LocalPerfectoid.Questions.Q30.SquareDisc
public import LocalPerfectoid.Questions.Q30.Transpose
public import LocalPerfectoid.Questions.Q30.GaussSquare

/-!
# The ordinary disc presentation on every interval

Move the variable X past all the added Tate variables. The image of
the actual chart is closed and contains X and all squares. Its kernel
at zero and principal ideal contraction agree with the coefficientwise
tests for the original ordering.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc Patching PairedLift
variable {F : Type} [Field F] {l r : ℝ} {n : ℕ}

abbrev Coeff (F : Type) [Field F] (l r : ℝ) (n : ℕ) :=
  Restricted.Gauss n (SectionRing F l r)

def asDisc (F : Type) [Field F] (l r : ℝ) (n : ℕ) :
    WithVars F l r n →+* Series (Coeff F l r n) :=
  (transpose n _).toRingHom.comp (embedVars F l r n)

theorem norm_asDisc (x : WithVars F l r n) : ‖asDisc F l r n x‖ = ‖x‖ := by
  change ‖transpose n _ (embedVars F l r n x)‖ = _
  rw [norm_transpose]
  apply le_antisymm
  · obtain ⟨i,hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm (embedVars F l r n x)
    rw [← hi,coeff_embed]
    exact MvPowerSeries.norm_coeff_le_norm x i
  obtain ⟨i,hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm x
  rw [← hi]
  exact MvPowerSeries.norm_coeff_le_norm (embedVars F l r n x) i

theorem asDisc_isometry : Isometry (asDisc F l r n) :=
  AddMonoidHomClass.isometry_of_norm _ norm_asDisc

theorem asDisc_zero (x : WithVars F l r n) :
    entry 0 (asDisc F l r n x) = zeroVars F l r n x := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  change MvPowerSeries.coeff i (entry 0 (transpose n _ (embedVars F l r n x))).val = _
  rw [coeff_transpose,coeff_embed]
  rfl

theorem asDisc_X : X ∈ (asDisc F l r n).range := by
  refine ⟨algebraMap (Piece F l r) _ (variableX F l r),?_⟩
  have he : embedVars F l r n (algebraMap (Piece F l r) _ (variableX F l r)) =
      algebraMap (Raw F l r) _ X := by
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro i
    rw [coeff_embed,MvPowerSeries.coe_algebraMap_isRestrictedSubring,
      MvPowerSeries.coe_algebraMap_isRestrictedSubring,MvPowerSeries.coeff_C,MvPowerSeries.coeff_C]
    split <;> rfl
  rw [asDisc,RingHom.comp_apply,he]
  exact transpose_X n _

theorem asDisc_dvd (x y : WithVars F l r n) (hx : entry 0 (asDisc F l r n x) ≠ 0)
    (hd : asDisc F l r n x ∣ asDisc F l r n y) : x ∣ y := by
  rw [asDisc_zero] at hx
  rw [dvd_vars_iff x hx]
  change transpose n _ (embedVars F l r n x) ∣ transpose n _ (embedVars F l r n y) at hd
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (transpose n (SectionRing F l r)).symm hd

variable [CharP F 2]

theorem section_char (F : Type) [Field F] [CharP F 2] (l r : ℝ) :
    CharP (SectionRing F l r) 2 := by
  have : Nontrivial (SectionRing F l r) := NormOneClass.nontrivial
  exact charP_of_injective_ringHom (c (k := Residue F) l r).injective 2

theorem outer_square (x : Outer F l r n) : x ^ 2 ∈ (embedVars F l r n).range := by
  let := section_char F l r
  have : CharP (Raw F l r) 2 := charP_of_injective_ringHom (f := C)
    (fun x y h ↦ by simpa using congrArg (entry 0) h) 2
  apply (range_iff _).mpr
  intro i
  obtain ⟨y,hy⟩ := Restricted.coeff_gauss_square x i
  rw [hy]
  exact square_mem_chart y

theorem asDisc_square (y : Series (Coeff F l r n)) : y ^ 2 ∈ (asDisc F l r n).range := by
  obtain ⟨x,rfl⟩ := (transpose n (SectionRing F l r)).surjective y
  obtain ⟨a,ha⟩ := outer_square x
  exact ⟨a,(congrArg (transpose n _) ha).trans (map_pow _ x 2)⟩

theorem asDisc_kernel (hl : l < b) (h : l ≤ r) (I : Ideal (WithVars F l r n))
    (hi : ∀ x, x ∈ I ↔ entry 0 (asDisc F l r n x) = 0) : I.FG := by
  have he : I = RingHom.ker (zeroVars F l r n) := by
    ext x
    rw [hi,asDisc_zero,RingHom.mem_ker]
  rw [he]
  exact kernel_finite hl h n

theorem coeff_square_norm (h : l ≤ r) (x : Coeff F l r n) : ‖x ^ 2‖ = ‖x‖ ^ 2 := by
  let := section_char F l r
  exact Restricted.norm_gauss_square
    (fun a ↦ norm_pow_mul (Residue F) h a (by decide : 0 < 2)) x

theorem asDisc_squared_constant (c : Coeff F l r n) : C (c^2) ∈ (asDisc F l r n).range := by
  rw [map_pow]
  exact asDisc_square _

/-- Once scalar square quotients are noetherian, every integral monic
polynomial with square coefficients has a lift with noetherian quotient. -/
theorem monic_quotient (hl : l < b) (h : l ≤ r)
    (hs : ∀ (c : Coeff F l r n) (d : WithVars F l r n), c ≠ 0 →
      asDisc F l r n d = C (c^2) → IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {d}))
    {P : Polynomial (Coeff F l r n)} (hP : IntegralMonic P)
    (hp : ∀ k, ∃ a, P.coeff k = a^2) :
    ∃ g : WithVars F l r n, asDisc F l r n g = poly P ∧
      IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {g}) := by
  let := section_char F l r
  let := Restricted.gauss_char n (SectionRing F l r)
  let := domain F h
  let := ordinary_domain (Residue F) h
  exact quotient_of_square_coefficients (asDisc F l r n) asDisc_isometry.injective
    asDisc_isometry.isClosedEmbedding.isClosed_range asDisc_X asDisc_squared_constant
    (coeff_square_norm h) hs asDisc_dvd (asDisc_kernel hl h) hP hp

end ScottishThirty.Deformation.Range
end
