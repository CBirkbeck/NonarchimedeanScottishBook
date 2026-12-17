module
public import LocalPerfectoid.Questions.Q21.TwentyOneAdvance
public import LocalPerfectoid.Questions.Q21.TwentyOneTopology
public import LocalPerfectoid.Questions.Q21.TwentyOneDerivation
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# Base change at the branch point in Problem 21

Adjoin a (p+1)-st root of the initial coordinate. The ring has a nonzero
continuous tangent vector at the origin.
-/

@[expose] public section
namespace ScottishTwentyOne
noncomputable section
open Polynomial TrivSqZeroExt TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {B : Type*} [CommRing B] (p : ℕ) (z : B)

abbrev parameter := AdjoinRoot.root (X ^ (p + 1) - C z)

theorem relation : parameter p z ^ (p + 1) = algebraMap B (Ramified p z) z := by
  have h := AdjoinRoot.eval₂_root (X ^ (p + 1) - C z)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

theorem finite_free :
    Module.Finite B (Ramified p z) ∧ Module.Free B (Ramified p z) := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow_sub_C z (Nat.succ_ne_zero p))
  exact ⟨Module.Finite.of_basis b.basis, Module.Free.of_basis b.basis⟩

section Tangent
variable {K : Type*} [Field K] (e : B →+* K) (hz : e z = 0)

include hz in
theorem tangent_eq_zero (hp : 0 < p) :
    eval₂ ((inlHom K K).comp e) (inr 1) (X ^ (p + 1) - C z) = 0 := by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, hz, map_zero, sub_zero]
  exact pow_eq_zero_of_le (show 2 ≤ p + 1 by omega) ((sq _).trans (inr_mul_inr K _ _))

def branchTangent (hp : 0 < p) : Ramified p z →+* TrivSqZeroExt K K :=
  AdjoinRoot.lift _ _ (tangent_eq_zero p z e hz hp)

theorem branchTangent_parameter (hp : 0 < p) :
    branchTangent p z e hz hp (parameter p z) = inr 1 :=
  AdjoinRoot.lift_root _

theorem continuous_branchTangent [TopologicalSpace B] [TopologicalSpace K]
    [IsTopologicalRing K] [TopologicalSpace (Ramified p z)] [IsModuleTopology B (Ramified p z)]
    (hp : 0 < p) (he : Continuous e) : Continuous (branchTangent p z e hz hp) := by
  apply IsModuleTopology.continuous_of_ringHom (R := B)
  have h : (branchTangent p z e hz hp).comp (algebraMap B _) = (inlHom K K).comp e :=
    RingHom.ext fun _ ↦ AdjoinRoot.lift_of (tangent_eq_zero p z e hz hp)
  rw [h]
  exact TrivSqZeroExt.continuous_inl.comp he

end Tangent

variable [UniformSpace B] [IsTopologicalRing B] [IsTateRing B] [IsUniformAddGroup B]
    [CompleteSpace B] [T2Space B]

theorem branch_not_perfectoid [hp : Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (e : B →+* K) (he : Continuous e) (hz : e z = 0) :
    ¬ IsPerfectoidTateRing p (Ramified p z) := by
  intro h
  have hc := continuous_branchTangent p z e hz hp.out.pos he
  have hv := derivation_vanishes p (branchTangent p z e hz hp.out.pos)
    (TrivSqZeroExt.continuous_fst.comp hc) (TrivSqZeroExt.continuous_snd.comp hc) (parameter p z)
  rw [branchTangent_parameter, snd_inr] at hv
  exact one_ne_zero hv

omit [IsTateRing B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
/-- Density on the base implies density after adjoining the root. -/
theorem dense_adjoin {K : Type*} [Field K] (f : K →+* B) (x : ℕ → B)
    (hd : Dense (Subring.closure (Set.range f ∪ Set.range x) : Set B)) :
    let g := algebraMap B (Ramified p z)
    Dense (Subring.closure (insert (parameter p z)
      (Set.range (g.comp f) ∪ Set.range (g ∘ x))) : Set (Ramified p z)) := by
  intro g
  let U := Subring.closure (insert (parameter p z) (Set.range (g.comp f) ∪ Set.range (g ∘ x)))
  have hh : Subring.closure (Set.range f ∪ Set.range x) ≤ U.comap g := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact Subring.subset_closure (Set.mem_insert_of_mem _ (.inl ⟨a, rfl⟩))
    · exact Subring.subset_closure (Set.mem_insert_of_mem _ (.inr ⟨i, rfl⟩))
  have base (a : B) : g a ∈ U.topologicalClosure :=
    map_mem_closure (continuous_ramified p z) (hd a) (fun _ h ↦ hh h)
  have ht : parameter p z ∈ U.topologicalClosure :=
    U.le_topologicalClosure (Subring.subset_closure (Set.mem_insert _ _))
  intro a
  change a ∈ U.topologicalClosure
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact mul_mem (base c) (pow_mem ht n)

/-- On the concrete finite free algebra B[t]/(t^(p+1)-x₀), the field test
fails as soon as the base has the displayed tower coordinates and augmentation.
There is no perfectoidness assumption on B and no assumption on its points. -/
theorem ramified_counterexample [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    (f : K →+* B) (e : B →+* K) (he : Continuous e)
    (s : B) (hs : IsPseudoUniformizer s)
    (x : ℕ → B) (hx : ∀ i, IsPowerBounded (x i))
    (ht : ∀ i, x (i + 1) ^ p - s ^ p * x (i + 1) = x i) (hz : e (x 0) = 0)
    (hd : Dense (Subring.closure (Set.range f ∪ Set.range x) : Set B)) :
    (¬ IsPerfectoidTateRing p (Ramified p (x 0))) ∧
    ∀ v : spa (powerBoundedSubring (Ramified p (x 0))),
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion := by
  let g := algebraMap B (Ramified p (x 0))
  have hg : Continuous g := continuous_ramified p _
  have h : PullbackTower p (g s) (parameter p (x 0)) (g ∘ x) := by
    refine ⟨(relation p _).symm, fun i ↦ ?_⟩
    simpa only [Function.comp_apply, map_sub, map_pow, map_mul] using congrArg g (ht i)
  refine ⟨branch_not_perfectoid p _ e he hz, fun v ↦ ?_⟩
  exact perfectoid_residues (g.comp f) ⟨_, isRingOfIntegralElements_powerBoundedSubring _⟩
    (hs.map hg)
    (fun i ↦ mem_powerBoundedSubring.mpr ((hx i).map_of_isTateRing hg.continuousAt))
    (Or.inl h) (dense_adjoin p (x 0) f x hd) v

end
end ScottishTwentyOne
