module
public import LocalPerfectoid.Questions.Q20.ScalarContent
import TauCeti.RingTheory.Huber.TateGauge.Normed
import TauCeti.RingTheory.Huber.OpenMapping
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.LinearCombination

/-! # Uniform scalar denominators from arbitrary convergent combinations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty ENNReal

private theorem normed_bound {A I : Type} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [IsTateRing A] [TopologicalSpace I] [DiscreteTopology I]
    (d z : A) (y : I → powerBoundedSubring A) (hy : ∀ i, ‖(y i).val‖ ≤ 1)
    (h : ∀ c : I → A, Tendsto c cofinite (𝓝 0) →
      ∃ b : A, d * b = z * ∑' i, c i * (y i).val)
    {w : A} (hw : IsPseudoUniformizer w) :
    ∃ N : ℕ, ∀ i, ∃ b : powerBoundedSubring A, d * b.val = w ^ N * z * (y i).val := by
  classical
  let e : lp (fun _ : I ↦ A) ∞ :=
    ⟨fun i ↦ (y i).val, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact hy i⟩⟩
  let l : C₀(I, A) →L[A] A := linearCombination A e
  let M : Submodule A (C₀(I, A) × A) :=
    { carrier := {x | d * x.2 = z * l x.1}
      zero_mem' := by simp
      add_mem' := by
        intro x t hx ht
        change d * x.2 = z * l x.1 at hx
        change d * t.2 = z * l t.1 at ht
        change d * (x.2 + t.2) = z * l (x.1 + t.1)
        rw [map_add, mul_add, mul_add, hx, ht]
      smul_mem' := by
        intro a x hx
        change d * x.2 = z * l x.1 at hx
        change d * (a • x.2) = z * l (a • x.1)
        rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hx, mul_left_comm z] }
  have hcl : IsClosed (M : Set (C₀(I, A) × A)) :=
    isClosed_eq (continuous_const.mul continuous_snd)
      (continuous_const.mul (l.continuous.comp continuous_fst))
  have : CompleteSpace M := hcl.completeSpace_coe
  let f := (LinearMap.fst A C₀(I, A) A).comp M.subtype
  have hf : Continuous f := continuous_fst.comp continuous_subtypeVal
  have hf' : Function.Surjective f := by
    intro c
    obtain ⟨b, hb⟩ := h c c.tendsto_cofinite
    refine ⟨⟨(c, b), ?_⟩, rfl⟩
    change d * b = z * linearCombination A e c
    rw [linearCombination_apply]
    exact hb
  have ho := LinearMap.isOpenMap_of_isTateRing (A := A) (M := M) (N := C₀(I, A)) f hf'
    (hf.continuousAt (x := 0))
  let U : Set M := {x | x.val.2 ∈ powerBoundedSubring A}
  have hU : IsOpen U :=
    (isOpen_powerBoundedSubring _).preimage (continuous_snd.comp continuous_subtypeVal)
  have hn : f '' U ∈ 𝓝 (0 : C₀(I, A)) :=
    (ho U hU).mem_nhds ⟨0, Subring.zero_mem _, map_zero f⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨N, hN⟩ := (hw.isTopologicallyNilpotent.eventually_mem (Metric.ball_mem_nhds _ hε)).exists
  refine ⟨N, fun i ↦ ?_⟩
  have hm : single i (w ^ N) ∈ Metric.ball (0 : C₀(I, A)) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_single]
    simpa only [Metric.mem_ball, dist_zero_right] using hN
  obtain ⟨x, hx, he⟩ := hball hm
  refine ⟨⟨x.val.2, hx⟩, ?_⟩
  have hh : d * x.val.2 = z * linearCombination A e (f x) := x.property
  rw [he, linearCombination_single, smul_eq_mul, ← mul_assoc, mul_comm z] at hh
  exact hh

/-- If every null combination is divisible after a fixed scalar, all
individual quotients admit one common denominator. Projection of the
closed solution submodule is open, so no uniqueness condition is needed. -/
theorem bound {A I : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsUniform A]
    (d z : A) (y : I → powerBoundedSubring A)
    (h : ∀ c : I → A, Tendsto c cofinite (𝓝 0) →
      ∃ b : A, d * b = z * ∑' i, c i * (y i).val)
    {w : A} (hw : IsPseudoUniformizer w) :
    ∃ N : ℕ, ∀ i, ∃ b : powerBoundedSubring A, d * b.val = w ^ N * z * (y i).val := by
  let D : TateNormDatum A :=
    ⟨powerBoundedSubring A, isOpen_powerBoundedSubring _,
      IsUniform.isBounded_powerBoundedSubring, hw.isUnit.unit, hw.isTopologicallyNilpotent,
      mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
        hw.isTopologicallyNilpotent), 1 / 2, by norm_num, by norm_num⟩
  let := tateNormedCommRing D
  have := isUltrametricDist_tateNormedCommRing D
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact normed_bound d z y
    (fun i ↦ by rw [norm_tateNormedCommRing]; exact tateNorm_le_one_of_mem D (y i).property) h hw

end ScottishTwenty.Content
end
