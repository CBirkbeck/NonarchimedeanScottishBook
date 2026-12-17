module
public import LocalPerfectoid.Questions.Q25.Affinoid
public import LocalPerfectoid.Questions.Q18.Analytic
public import TauCeti.RingTheory.Affinoid.FiniteMap

/-! # The stationary analytic completion and its canonical reduction -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Affinoid
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Topology ScottishEighteen
open ScottishTwentyOne.Tilde
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "Red" => CanonicalReduction A
local notation "onPB" => f.powerBoundedMap hA hA
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

include hA hf hi in
theorem embedding (i j : ℕ) (h : i ≤ j) : IsEmbedding (step f.toRingHom i j h) := by
  have := hA.isNoetherianRing
  have he := (hA.isClosedEmbedding_of_finite_injective f hf hi).isEmbedding
  rw [step, RingHom.coe_pow]
  generalize j - i = n
  induction n with
  | zero => exact IsEmbedding.id
  | succ n ih => exact ih.comp he

variable [Nontrivial A]

include hA in
theorem reduction_nontrivial : Nontrivial Red := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have hs := hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk (topologicallyNilpotentIdeal A) 1 = 0 by rw [map_one]; exact h))
  rw [Subring.coe_one, ← map_one (algebraMap K A), supSeminorm_algebraMap, norm_one] at hs
  exact lt_irrefl _ hs

include hA in
theorem reduction_char : CharP Red p := by
  have := reduction_nontrivial hA
  have : CharP 𝓀[K] p := Disc.residue_char p
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap 𝓀[K] Red),
    CharP.cast_eq_zero 𝓀[K] p, map_zero]

/-- The test is independent of any auxiliary presentation of the affinoid. -/
def Condition : Prop :=
  letI := hA.isNagata_canonicalReduction
  letI := reduction_char hA p
  Generic.Test p τ

variable [IsReduced A]

include hf hi in
theorem reduction_criterion : Surjective (fun x : Tower τ ↦ x ^ p) ↔ Condition hA f p := by
  have := reduction_nontrivial hA
  have := hA.isNoetherianRing
  have := hA.finiteType_canonicalReduction
  have := hA.isNagata_canonicalReduction
  have := reduction_char hA p
  have : CharP 𝓀[K] p := Disc.residue_char p
  have : PerfectRing 𝓀[K] p := Disc.residue_perfect p
  exact Generic.criterion p 𝓀[K] τ
    ((f.injective_reductionMap_iff_injective hA hA (hA.isStrictMap_of_finite f hf)).mpr hi)

variable [IsTateRing A] {π : A} (hπ : IsPseudoUniformizer π)

local notation "t" => step f.toRingHom
local notation "e" => embedding hA f hf hi

/-- The separated completion of the stationary ring colimit. -/
abbrev Limit := Analytic.Limit (A := fun _ ↦ A) t e hπ

omit [Nontrivial A] in
theorem presentation :
    Presentation onPB (Analytic.inclusion (A := fun _ ↦ A) t e hπ) := by
  have := hA.isUniform
  refine ⟨fun i ↦ (Analytic.closed (A := fun _ ↦ A) t e hπ i).continuous,
    fun i ↦ pb_embedding (Analytic.closed (A := fun _ ↦ A) t e hπ i), ?_,
    Analytic.dense (A := fun _ ↦ A) t e hπ⟩
  intro i a
  have h := DFunLike.congr_fun
    (Analytic.compatible (A := fun _ ↦ A) t e hπ i (i + 1) (Nat.le_succ _)) a.val
  rw [RingHom.comp_apply, step, Nat.add_sub_cancel_left, pow_one] at h
  rw [AlgHom.coe_powerBoundedMap]
  exact h

omit [Nontrivial A] in
theorem comparison :
    (∃ E : Space (Limit hA f hf hi hπ) ≃ₜ
      Compatible (D := fun _ ↦ A) t (fun i j h ↦ (e i j h).continuous),
      ∀ x i, (E x).val i = pull (Analytic.inclusion (A := fun _ ↦ A) t e hπ i)
        ((presentation hA f hf hi hπ).continuous i) x) ∧
    (letI := hA.isUniform
     Descends (D := fun _ : ℕ ↦ A) (Analytic.inclusion (A := fun _ ↦ A) t e hπ)
      (fun i ↦ (Analytic.closed (A := fun _ ↦ A) t e hπ i).isEmbedding)) := by
  have := hA.isUniform
  exact Analytic.comparison (A := fun _ ↦ A) t e hπ

/-- Finite injective self-maps of reduced distinguished affinoids.
No further choice of generic-point data or of a norm on the limit is required. -/
theorem perfectoid_iff {I : Type} [Fintype I] (q : ↥(Disc.Tate I K) →ₐ[K] A)
    (hq : Surjective (q.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) hA)) :
    IsPerfectoidTateRing p (Limit hA f hf hi hπ) ↔ Condition hA f p := by
  have := hA.isUniform
  exact ((presentation hA f hf hi hπ).perfectoid_iff_reduction p
    (data hA f p q hq)).trans (reduction_criterion hA f hf hi p)

end ScottishTwentyFive.Affinoid
end
