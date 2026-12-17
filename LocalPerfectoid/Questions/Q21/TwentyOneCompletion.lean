module

public import LocalPerfectoid.Questions.Q21.TwentyOneGauss
public import LocalPerfectoid.Questions.Q21.TwentyOneRamified
public import LocalPerfectoid.Questions.Q21.TwentyOneMixed
public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Analysis.Normed.Field.Basic

/-!
# Completing the Gauss tower for Problem 21

We construct the base as the norm completion of a directed union of polynomial
rings. The coordinates come from this union, and evaluation at the origin
extends by continuity. The ramified pullback has perfectoid completed residue
fields in characteristic p, although the ring itself is not perfectoid.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum UniformSpace
open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (c : K)
    [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

/-- The completed direct limit with the Gauss norm. -/
abbrev B := Completion (B₀ p c)

scoped instance mulNorm : NormMulClass (B p c) where
  norm_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simpa only [← Completion.coe_mul, Completion.norm_coe] using norm_mul x y

scoped instance oneNorm : NormOneClass (B p c) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

scoped instance ultra : IsUltrametricDist (B p c) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih x y =>
    simpa only [← Completion.coe_add, Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max x y

scoped instance tate : IsTateRing (B p c) := IsTateRing.of_normedAlgebra K _

theorem pmul : IsPowMul (‖·‖ : B p c → ℝ) := fun x {_} _ ↦ norm_pow x _

scoped instance uniform : IsUniform (B p c) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B p c)
  exact IsUniform.of_isPowMul hπ (pmul p c)

theorem integral_iff (x : B p c) : x ∈ powerBoundedSubring (B p c) ↔ ‖x‖ ≤ 1 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B p c)
  exact mem_powerBoundedSubring.trans (hπ.isPowerBounded_iff_norm_le_one (pmul p c))

/-- The image of the coordinate at level i. -/
def Z (i : ℕ) : B p c := Completion.coeRingHom (z p c i)

@[simp] theorem norm_Z (i : ℕ) : ‖Z p c i‖ = 1 :=
  (Completion.norm_coe _).trans (norm_z p c i)

/-- The continuous structure map. -/
def scalar : K →+* B p c := Completion.coeRingHom.comp (algebraMap K (B₀ p c))

theorem scalar_continuous : Continuous (scalar p c) :=
  (Completion.continuous_coe _).comp (continuous_algebraMap K _)

scoped instance domain : IsDomain (B p c) := by
  have : NoZeroDivisors (B p c) := by
    constructor
    intro x y h
    have he := congrArg norm h
    rw [norm_mul, norm_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at he
    exact he
  have : Nontrivial (B p c) := ⟨1, 0, norm_ne_zero_iff.mp (norm_one.trans_ne one_ne_zero)⟩
  exact NoZeroDivisors.to_isDomain _

scoped instance char [CharP K p] : CharP (B p c) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (scalar p c), CharP.cast_eq_zero, map_zero])

@[simp] theorem norm_scalar (a : K) : ‖scalar p c a‖ = ‖a‖ :=
  (Completion.norm_coe _).trans (norm_const p c a)

theorem transition_Z (i : ℕ) :
    Z p c (i + 1) ^ p - scalar p c c * Z p c (i + 1) = Z p c i := by
  unfold Z scalar
  rw [RingHom.comp_apply, ← map_pow, ← map_mul, ← map_sub, step_eq]

theorem dense_Z :
    Dense (Subring.closure (Set.range (scalar p c) ∪ Set.range (Z p c)) : Set (B p c)) := by
  let U := Subring.closure (Set.range (scalar p c) ∪ Set.range (Z p c))
  have h : Subring.closure (Set.range (algebraMap K (B₀ p c)) ∪ Set.range (z p c)) ≤
      U.comap Completion.coeRingHom := by
    apply Subring.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  apply Completion.denseRange_coe.mono
  rintro _ ⟨a, rfl⟩
  exact h (by rw [z_generates]; trivial)

variable [CompleteSpace K]

def origin : B p c →+* K :=
  Completion.extensionHom (augmentation p c) (augmentation_continuous p c)

theorem continuous_origin : Continuous (origin p c) := Completion.continuous_extension

@[simp] theorem origin_Z (i : ℕ) : origin p c (Z p c i) = 0 :=
  (Completion.extensionHom_coe _ _ _).trans (augmentation_z p c i)

abbrev A := Ramified p (Z p c 0)

/-- The complete ramified algebra has perfectoid residue fields at all points
and fails perfectoidness at the specified prime. -/
theorem counterexample [CharP K p] [PerfectRing K p]
    (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    (¬ IsPerfectoidTateRing p (A p c)) ∧
    ∀ v : spa (powerBoundedSubring (A p c)),
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion := by
  refine ramified_counterexample p (scalar p c) (origin p c) (continuous_origin p c)
    (scalar p c s) (hs.map (scalar_continuous p c)) (Z p c)
    (fun i ↦ IsPowerBounded.of_norm_le_one (norm_Z p c i).le) ?_ (origin_Z p c 0) (dense_Z p c)
  intro i
  rw [← map_pow, ← he]
  exact transition_Z p c i

end ScottishTwentyOne.Gauss
