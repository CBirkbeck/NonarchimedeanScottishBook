module
public import LocalPerfectoid.Questions.Q25.TwentyFiveDisc
public import LocalPerfectoid.Questions.Q25.TwentyFiveCompletion
public import TauCeti.RingTheory.Affinoid.FiniteMap
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The completed direct limit of a finite flat self-map of the closed polydisc

The transition is any finite flat K-algebra endomorphism of the analytic
Tate algebra. Its isometry and the density and integrality statements used in
the Jacobian criterion are conclusions, so no separate model of the limit
needs to be supplied.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Disc
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open scoped NormedField Valued

private theorem flat_injective {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] (f : R →+* S) (hf : f.Flat) : Function.Injective f := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  exact FaithfulSMul.algebraMap_injective R S

variable {I K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "T" => Tate I K
local instance : IsTateRing T := IsTateRing.of_normedAlgebra K T

variable (f : ↥(Tate I K) →ₐ[K] ↥(Tate I K))

/-- The norm is characterised by testing topological nilpotence after
rescaling by nonzero elements of the base field. -/
theorem norm_eq_of_inducing (hf : Topology.IsInducing f) (x : T) :
    ‖f x‖ = ‖x‖ := by
  have hc (u : K) (hu : u ≠ 0) : ‖x‖ < ‖u‖ ↔ ‖f x‖ < ‖u‖ := by
    have H : IsTopologicallyNilpotent (u⁻¹ • x) ↔ IsTopologicallyNilpotent (f (u⁻¹ • x)) := by
      unfold IsTopologicallyNilpotent
      rw [hf.tendsto_nhds_iff]
      simp only [Function.comp_def, map_pow, map_zero]
    rw [isTopologicallyNilpotent_iff_norm_lt_one, isTopologicallyNilpotent_iff_norm_lt_one,
      map_smul, norm_smul, norm_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.mpr hu),
      inv_mul_lt_one₀ (norm_pos_iff.mpr hu)] at H
    exact H
  have match_norm (y : T) (hy : y ≠ 0) : ∃ a : K, a ≠ 0 ∧ ‖a‖ = ‖y‖ := by
    obtain ⟨m, hm⟩ := _root_.MvPowerSeries.exists_norm_coeff_eq_norm y
    exact ⟨_, norm_pos_iff.mp (hm.symm ▸ (norm_pos_iff.mpr hy)), hm⟩
  by_cases hx : x = 0
  · rw [hx, map_zero]
  obtain ⟨a, ha, ea⟩ := match_norm x hx
  have hy : f x ≠ 0 := by
    intro e
    exact (lt_irrefl ‖x‖) ((hc a ha).mpr (by rw [e, norm_zero, ea]; exact norm_pos_iff.mpr hx)
      |>.trans_eq ea)
  obtain ⟨b, hb, eb⟩ := match_norm (f x) hy
  exact le_antisymm
    (not_lt.mp fun h ↦ (lt_irrefl ‖f x‖) (((hc b hb).mp (h.trans_eq eb.symm)).trans_eq eb))
    (not_lt.mp fun h ↦ (lt_irrefl ‖x‖) (((hc a ha).mpr (h.trans_eq ea.symm)).trans_eq ea))

variable [CompleteSpace K] [Fintype I] (hfin : f.Finite) (hflat : f.toRingHom.Flat)

include hfin hflat in
theorem norm_eq (x : T) : ‖f x‖ = ‖x‖ := by
  have aff : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have : IsNoetherianRing T := aff.isNoetherianRing
  exact norm_eq_of_inducing f
    (aff.isClosedEmbedding_of_finite_injective f hfin (flat_injective _ hflat)).isInducing x

/-- The completed direct limit of the given finite flat endomorphism. -/
abbrev completedTower := Isometric.Limit f.toRingHom (norm_eq f hfin hflat)

/-- The actual action of the endomorphism on integral Tate series. -/
def onIntegral := Isometric.integral f.toRingHom (norm_eq f hfin hflat)

theorem onIntegral_coe (x : powerBoundedSubring (Tate I K)) :
    (onIntegral f hfin hflat x : T) = f x := rfl

theorem onIntegral_constant (a : 𝒪[K]) :
    onIntegral f hfin hflat (constant a) = constant a := by
  apply Subtype.ext
  rw [onIntegral_coe, constant_coe, f.commutes]

/-- Polynomial substitution induced on the reduction of the unit ball. -/
def specialFibre := reductionMap (K := K) (I := I) (onIntegral f hfin hflat)

theorem specialFibre_coord (i : I) :
    specialFibre f hfin hflat (MvPolynomial.X i) = red (onIntegral f hfin hflat (coord i)) := by
  rw [specialFibre, reductionMap, MvPolynomial.aeval_X]

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

/-- The analytic ring criterion for a finite flat self-map of the closed
polydisc over a perfectoid field. The test is the vanishing of every
Jacobian entry of the d-th iterate on the residue polynomial algebra. -/
theorem problem25_polydisc :
    IsPerfectoidTateRing p (completedTower f hfin hflat) ↔
    ∀ a i : I, MvPolynomial.pderiv i
      (((specialFibre f hfin hflat).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0 :=
  jacobian_iff p (onIntegral f hfin hflat) (onIntegral_constant f hfin hflat)
    (Isometric.presentation f.toRingHom (norm_eq f hfin hflat))

end ScottishTwentyFive.Disc
