module
public import LocalPerfectoid.Questions.Q25.ModelScalarFraction
import TauCeti.RingTheory.Valuation.Continuous.Valued

/-! # Detecting power approximation on the rank-one residues of the prescribed model -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

section Residue

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

variable (f : A →+* A) (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus ≃ₜ Isometric.compatible f)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

variable (p : ℕ) [Fact p.Prime]

/-- Perfectoidness of the completed residue field with the valuation
topology at a point of the submitted affinoid. -/
def PerfectAt (y : spa S.plus) : Prop :=
  letI := (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp y.property).1
  IsPerfectoidTateRing p (residueFieldValuation y.val).Completion

theorem perfectAt [IsPerfectoidTateRing p B] (y : spa S.plus) : PerfectAt S p y := by
  let H := (residueFieldValuation y.val).Completion
  let g := residueFieldCompletionMap y.val
  have hy := ((mem_spa_iff _ _).mp y.property).1
  let _ := (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hy
  have hg : Continuous g := continuous_residueFieldCompletionMap hy
  have : IsUniform H := uniform_valued_tate
  apply dense_fractions p g hg
  apply (dense_ratios y.val).mono
  rintro _ ⟨a, b, hb, rfl⟩
  exact ⟨a, b, isUnit_iff_ne_zero.mpr hb, div_mul_cancel₀ _ hb⟩

include hv in
theorem residue_power (hl : LocallyApproximable S hs Q hQ P v hc hp)
    (y : spa S.plus) (hy : PerfectAt S p y) (a : powerBoundedSubring A) (m : ℕ) :
    ∃ n : ℕ, ∃ b c : A, y.val.valuation (v 0 a * (v n c) ^ (p ^ m) - (v n b) ^ (p ^ m)) <
      y.val.valuation ((v n c) ^ (p ^ m)) := by
  let H := (residueFieldValuation y.val).Completion
  let g := residueFieldCompletionMap y.val
  have hcont := ((mem_spa_iff _ _).mp y.property).1
  let _ := (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hcont
  have : IsPerfectoidTateRing p H := hy
  have hg : Continuous g := continuous_residueFieldCompletionMap hcont
  have hpb : g (v 0 a) ∈ powerBoundedSubring H := plus hg _ (plus (hc 0) _ a.property)
  obtain ⟨u, w, hw⟩ := deep_mod_p p m (⟨_, hpb⟩ : powerBoundedSubring H)
  have hu : IsTopologicallyNilpotent (g (v 0 a) - (u : H) ^ (p ^ m)) := by
    have h := congrArg (powerBoundedSubring H).subtype hw
    change g (v 0 a) - (u : H) ^ (p ^ m) = _ at h
    rw [h, map_mul, map_natCast, mul_comm]
    exact (mem_powerBoundedSubring.mp w.property).isTopologicallyNilpotent_mul
      (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p)
  let U : Set H := {z | IsTopologicallyNilpotent (g (v 0 a) - z ^ (p ^ m))}
  have hU : IsOpen U := isOpen_setOf_isTopologicallyNilpotent.preimage
    (show Continuous (fun z : H ↦ g (v 0 a) - z ^ (p ^ m)) by fun_prop)
  obtain ⟨z, hz, ht⟩ := (dense_levels S hs Q hQ P v hc hp hl y).exists_mem_open hU ⟨u, hu⟩
  obtain ⟨n, b, c, hc₀, rfl⟩ := ratio_repr (fun i ↦ g.comp (v i)) f
    (fun i a ↦ congrArg g (hv i a)) hz
  change g (v n c) ≠ 0 at hc₀
  change IsTopologicallyNilpotent (g (v 0 a) - (g (v n b) / g (v n c)) ^ (p ^ m)) at ht
  have hlt := Valued.isContinuous_v.lt_one_of_isTopologicallyNilpotent ht
  have hpos : 0 < Valued.v (g (v n c) ^ (p ^ m)) :=
    (Valued.v (R := H)).pos_iff.mpr (pow_ne_zero _ hc₀)
  have hh := mul_lt_mul_of_pos_right hlt hpos
  rw [one_mul, ← map_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc₀),
    ← map_pow g, ← map_pow g, ← map_mul g, ← map_sub g] at hh
  refine ⟨n, b, c, ?_⟩
  rw [← valued_residueFieldCompletionMap, ← valued_residueFieldCompletionMap]
  exact hh

include hv he in
/-- For every compatible path, first pass to a vertical rank-one
generization in the given model. Its residue test is enough. -/
theorem of_rank_one (hl : LocallyApproximable S hs Q hQ P v hc hp)
    (H : ∀ y : spa S.plus, @ValuativeRel.IsRankLeOne _ _ y.val.toValuativeRel →
      PerfectAt S p y) : PathPowers f p := by
  intro x a m
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨w, hR, -, hw⟩ := rank_one_above y
  obtain ⟨n, b, c, h⟩ := residue_power S hs Q hQ P v hc hp f hv p hl w (H w hR) a m
  have h₀ (i : ℕ) : v i ((f ^ i) a) = v 0 a := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ']; exact (hv i _).trans ih
  refine ⟨n, b, c, ?_⟩
  rw [he, valuation_lt_iff, comap_vlt, ← valuation_lt_iff, map_sub, map_mul, h₀, map_pow, map_pow]
  exact hw _ _ h

end Residue

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] [IsTateRing A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

variable (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus ≃ₜ Isometric.compatible f.toRingHom)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

variable [IsUniform B]

include hA hf hv he in
/-- Perfectoidness of a prescribed locally approximable uniform model
is detected on rank-one completed residue fields alone. -/
theorem rank_iff (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    IsPerfectoidTateRing p B ↔ ∀ y : spa S.plus,
      @ValuativeRel.IsRankLeOne _ _ y.val.toValuativeRel → PerfectAt S p y := by
  refine ⟨fun _ y _ ↦ perfectAt S p y, fun H ↦ ?_⟩
  apply (perfectoid_iff hA f hf p S hs Q hQ P v hc hp hv e he hl).mpr
  apply (path_iff hA f hf p).mp
  exact of_rank_one S hs Q hQ P v hc hp f.toRingHom hv e he p hl H

include hA hf hv he in
/-- The same criterion with completed residue fields at all adic points. -/
theorem residues_iff (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    IsPerfectoidTateRing p B ↔ ∀ y : spa S.plus, PerfectAt S p y := by
  refine ⟨fun _ y ↦ perfectAt S p y, fun H ↦ ?_⟩
  exact (rank_iff hA f hf p S hs Q hQ P v hc hp hv e he hl).mpr (fun y _ ↦ H y)

end ScottishTwentyFive.Eventual.Model
end
