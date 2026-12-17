module

public import LocalPerfectoid.Questions.Q25.PointField

/-! # The Gauss field of a polydisc tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Disc
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open scoped NormedField Valued

variable {I K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "T" => Tate I K
local instance : IsTateRing T := IsTateRing.of_normedAlgebra K T

theorem normalize_denominator (b : T) (hb : b ≠ 0) : ∃ d : T, ‖d * b‖ = 1 := by
  obtain ⟨m, hm⟩ := _root_.MvPowerSeries.exists_norm_coeff_eq_norm b
  generalize _root_.MvPowerSeries.coeff m (b : MvPowerSeries I K) = c at hm
  refine ⟨algebraMap K T c⁻¹, ?_⟩
  rw [norm_mul, _root_.MvPowerSeries.norm_algebraMap_isRestrictedSubring, norm_inv, hm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]

variable [CompleteSpace K] [Fintype I] (F : ↥(Tate I K) →ₐ[K] ↥(Tate I K))
    (hfin : F.Finite) (hflat : F.toRingHom.Flat) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

/-- Any complete field realising the stationary Gauss path detects the whole limit. -/
theorem gauss_iff {H : Type*} [NontriviallyNormedField H] [IsUltrametricDist H]
    [CompleteSpace H] (P : GaussPath F.toRingHom H) :
    IsPerfectoidField p H ↔ IsPerfectoidTateRing p (completedTower F hfin hflat) :=
  P.field_iff_limit (norm_eq F hfin hflat) normalize_denominator
    (data p (onIntegral F hfin hflat) (onIntegral_constant F hfin hflat)) red_zero_iff

theorem residue_iff {H : Type*} [NontriviallyNormedField H] [IsUltrametricDist H]
    [CompleteSpace H] (P : GaussPath F.toRingHom H) :
    PerfectRing (normResidue H) p ↔ IsPerfectoidTateRing p (completedTower F hfin hflat) := by
  constructor
  · intro hr
    exact P.of_perfect_residue (norm_eq F hfin hflat) normalize_denominator
      (data p (onIntegral F hfin hflat) (onIntegral_constant F hfin hflat)) red_zero_iff
      hr.bijective_frobenius.surjective
  · intro ht
    have : IsPerfectoidField p H := (gauss_iff F hfin hflat p P).mpr ht
    have : CharP 𝓀[H] p := residue_char p
    exact residue_perfect p

/-- Ordinary residue perfection already detects perfectoidness in mixed characteristic. -/
theorem problem25_residue :
    PerfectRing (normResidue (pointField F hfin hflat)) p ↔
      IsPerfectoidTateRing p (completedTower F hfin hflat) :=
  residue_iff F hfin hflat p (Isometric.gaussPath _ (norm_eq F hfin hflat))

/-- The polydisc tower's completed Gauss field is perfectoid iff the
reduced d-th iterate has identically zero Jacobian. -/
theorem problem25_point :
    IsPerfectoidField p (pointField F hfin hflat) ↔
      ∀ a i : I, MvPolynomial.pderiv i
        (((specialFibre F hfin hflat).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0 :=
  (gauss_iff F hfin hflat p (Isometric.gaussPath _ (norm_eq F hfin hflat))).trans
    (problem25_polydisc F hfin hflat p)

end ScottishTwentyFive.Disc
