module

public import LocalPerfectoid.Questions.Q21.TwentyOneLevels
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty
public import TauCeti.RingTheory.Affinoid.Integral.Basic
public import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType

/-!
# The finite stages are affinoid

The completed polynomial level is a quotient of a one-variable Tate algebra.
We lift polynomial approximations with the Gauss bound and hence lift their
limits. Adjoining the branch parameter preserves affinoidness.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber UniformSpace Polynomial Filter Topology
open TauCeti.MvPowerSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "T" => _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)

def variableT : T := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩

theorem norm_variableT : ‖variableT (K := K)‖ = 1 :=
  _root_.MvPowerSeries.norm_X (c := fun _ : Fin 1 ↦ 1) _

theorem poly_norm_bound (g : K[X]) : ‖aeval (variableT (K := K)) g‖ ≤ gauss g := by
  conv_lhs => rw [g.as_sum_support_C_mul_X_pow, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (gauss.nonneg _)
  intro n _
  rw [map_mul, map_pow, aeval_C, aeval_X]
  apply (norm_mul_le _ _).trans
  rw [_root_.MvPowerSeries.norm_algebraMap_isRestrictedSubring]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((norm_pow_le _ _).trans (by rw [norm_variableT, one_pow]))).trans (coeff_le_gauss _ _)

variable (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] (i : ℕ)

def argument (_ : Fin 1) : L p c i := ⟨Z p c i, Z_mem p c i⟩

theorem argument_pb (j : Fin 1) : IsPowerBounded (argument p c i j) :=
  IsPowerBounded.of_norm_le_one (norm_Z p c i).le

def evalT : T →ₐ[K] L p c i :=
  { restrictedLift (continuous_algebraMap K (L p c i)) (argument_pb p c i) with
    commutes' := restrictedLift_algebraMap _ _ }

theorem evalT_poly (g : K[X]) : evalT p c i (aeval (variableT (K := K)) g) = stageL p c i g := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
      AlgHom.commutes, map_mul, map_pow]
    have hx : evalT p c i variableT = argument p c i 0 :=
      restrictedLift_X (continuous_algebraMap K _) (argument_pb p c i) 0
    rw [hx, show stageL p c i (C a) = algebraMap K (L p c i) a from
      Subtype.ext (stage_C p c i a)]
    rfl

theorem evalT_surjective [CompleteSpace K] : Function.Surjective (evalT p c i) := by
  intro x
  obtain ⟨v, hv, hx⟩ := mem_closure_iff_seq_limit.mp (dense_stageL p c i x)
  choose g hg using hv
  have hlim : Tendsto (fun n ↦ stageL p c i (g n)) atTop (𝓝 x) := by
    simpa only [hg] using hx
  have hC : CauchySeq (fun n ↦ aeval (variableT (K := K)) (g n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have H := hN m hm n hn
    change dist (stage p c i (g m)) (stage p c i (g n)) < ε at H
    rw [dist_eq_norm, ← map_sub, norm_stage] at H
    rw [dist_eq_norm, ← map_sub]
    exact (poly_norm_bound _).trans_lt H
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hC
  have hcont : Continuous (evalT p c i) := continuous_restrictedLift _ _
  refine ⟨u, tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hu) ?_⟩
  simpa only [Function.comp_def, evalT_poly] using hlim

theorem affinoid_L [CompleteSpace K] : IsAffinoidAlgebra K (L p c i) :=
  isAffinoidAlgebra_tate.of_surjective (evalT p c i) (evalT_surjective p c i)

theorem affinoid_D [CompleteSpace K] : IsAffinoidAlgebra K (D p c i) :=
  (affinoid_L p c i).adjoinRoot (monic_X_pow_sub_C _ (Nat.succ_ne_zero p))

end ScottishTwentyOne.Gauss
