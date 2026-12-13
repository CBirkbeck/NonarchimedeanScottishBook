module
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Analysis.Normed.Field.Completion
public import LocalPerfectoid.TwentyFiveGauss
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The canonical completed residue field at the stationary Gauss path

Extend the multiplicative norm on the direct limit to its fraction field
and complete. All the hypotheses on the point are then theorems.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Isometric
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped NNReal nonZeroDivisors NormedField Valued

variable {A : Type*} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] (f : A →+* A) (h : ∀ x, ‖f x‖ = ‖x‖)

instance : IsDomain (Colim f h) := by
  have : Nontrivial (Colim f h) := ⟨0,1,fun e ↦ zero_ne_one (α := ℝ) (by simpa using congrArg norm e)⟩
  have : NoZeroDivisors (Colim f h) := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    rw [← norm_eq_zero, norm_mul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hab
    exact hab
  exact NoZeroDivisors.to_isDomain _

/-- A type synonym to keep the Gauss norm local to this construction. -/
def Frac := FractionRing (Colim f h)

def gaussVal : Valuation (Colim f h) ℝ≥0 where
  toFun := (‖·‖₊)
  map_zero' := nnNorm_zero
  map_one' := nnNorm_one
  map_mul' := nnNorm_mul
  map_add_le_max' := IsUltrametricDist.nnNorm_add_le_max

omit [IsTateRing A] in
theorem good : (Colim f h)⁰ ≤ (gaussVal f h).supp.primeCompl := by
  intro a ha
  change ‖a‖₊ ≠ 0
  exact mt nnNorm_eq_zero.mp (mem_nonZeroDivisors_iff_ne_zero.mp ha)

def vf : Valuation (FractionRing (Colim f h)) ℝ≥0 :=
  (gaussVal f h).extendToLocalization (good f h) _

def absFrac : AbsoluteValue (FractionRing (Colim f h)) ℝ where
  toFun x := vf f h x
  map_mul' x y := by rw [map_mul, NNReal.coe_mul]
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := NNReal.coe_eq_zero.trans (vf f h).zero_iff
  add_le' x y := by
    have e := NNReal.coe_le_coe.mpr ((vf f h).map_add x y)
    rw [NNReal.coe_max] at e
    exact e.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

instance : NontriviallyNormedField (Frac f h) :=
  show NontriviallyNormedField (FractionRing (Colim f h)) from
  letI := (absFrac f h).toNormedField
  let j := algebraMap (Colim f h) (FractionRing (Colim f h))
  have eq (x) : ‖j x‖ = ‖x‖ :=
    congrArg NNReal.toReal ((gaussVal f h).extendToLocalization_apply_map_apply (good f h) (FractionRing (Colim f h)) x)
  have hc : Continuous j := by
    refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, eq]
  { (absFrac f h).toNormedField with
    non_trivial := by
      obtain ⟨a,ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := Colim f h)
      obtain ⟨h0,h1⟩ := isPseudoUniformizer_iff_norm_lt_one.mp (ha.map hc)
      exact ⟨(j a)⁻¹, by rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr h0)]; exact h1⟩ }

instance : IsUltrametricDist (Frac f h) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  have e := NNReal.coe_le_coe.mpr ((vf f h).map_add x y)
  rw [NNReal.coe_max] at e
  exact e

def toFrac : Colim f h →+* Frac f h :=
  algebraMap (Colim f h) (FractionRing (Colim f h))

theorem norm_toFrac (x) : ‖toFrac f h x‖ = ‖x‖ :=
  congrArg NNReal.toReal ((gaussVal f h).extendToLocalization_apply_map_apply (good f h) (FractionRing (Colim f h)) x)

/-- Completion of the fraction field of the normed direct limit. -/
abbrev gaussField := Completion (Frac f h)

def gaussPath : GaussPath f (gaussField f h) where
  ev n := Completion.coeRingHom.comp ((toFrac f h).comp (level f h n))
  norm_ev i x := by
    simp only [RingHom.comp_apply, Completion.coeRingHom_apply, Completion.norm_coe,
      norm_toFrac, norm_level]
  compat i x := congrArg (Completion.coeRingHom.comp (toFrac f h)) (adjacent f h i x)
  dense := by
    apply Dense.mono _ (show Dense (Set.range (Completion.coe' (α := Frac f h))) from
      Completion.denseRange_coe)
    rintro _ ⟨z,rfl⟩
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (Colim f h)
      (show FractionRing (Colim f h) from z)
    have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hne : toFrac f h b ≠ 0 := by rw [← norm_ne_zero_iff, norm_toFrac]; exact norm_ne_zero_iff.mpr hb'
    have eq : toFrac f h a = z * toFrac f h b := (div_eq_iff hne).mp he
    obtain ⟨i,x,y,rfl,rfl⟩ := repr₂ f h a b
    refine ⟨i,x,y,fun e ↦ hb' (by rw [e,map_zero]), ?_⟩
    exact (congrArg Completion.coeRingHom eq).trans (map_mul _ _ _)

end ScottishTwentyFive.Isometric

namespace ScottishTwentyFive.Disc
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open scoped NormedField Valued

variable {I K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "T" => Tate I K
local instance : IsTateRing T := IsTateRing.of_normedAlgebra K T

theorem normalize_denominator (b : T) (hb : b ≠ 0) : ∃ d : T, ‖d*b‖ = 1 := by
  obtain ⟨m,hm⟩ := _root_.MvPowerSeries.exists_norm_coeff_eq_norm b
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

/-- The field attached to one path of Gauss points in the closed polydisc tower. -/
abbrev pointField := Isometric.gaussField F.toRingHom (norm_eq F hfin hflat)

/-- Fix the valuation induced by the norm, even when a field is itself a completion. -/
abbrev normResidue (H : Type*) [NontriviallyNormedField H] [IsUltrametricDist H] := 𝓀[H]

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
