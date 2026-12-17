module
public import LocalPerfectoid.Questions.Q20.MonomialEvaluation
import Mathlib.Tactic.Ring

/-! # Multiplication with a monomial leading term reflects the Gauss lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra UniformSpace
open LocalPerfectoid.PerfectPoly
open scoped Pointwise

namespace Deform

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] (P : PairOfDefinition R) {w : R} (hw : IsPseudoUniformizer w)

local notation "U" => P.ringOfDefinition

omit [IsUniformAddGroup R] in
include hw in
lemma detect (hw' : w ∈ U) {a b : R} (ha : ∀ x, a * x ∈ U → x ∈ U)
    (hb : b ∈ U) (x : R) (h : (a + w * b) * x ∈ U) : x ∈ U := by
  have h₀ := hw.isTopologicallyNilpotent.mul_const x
  rw [zero_mul] at h₀
  obtain ⟨m, hm⟩ := (h₀.eventually (P.isOpen_ringOfDefinition.mem_nhds (U).zero_mem)).exists
  change w ^ m * x ∈ U at hm
  induction m with
  | zero => rwa [pow_zero, one_mul] at hm
  | succ m ih =>
    apply ih
    apply ha
    have h₁ := (U).mul_mem ((U).pow_mem hw' m) h
    have h₂ := (U).mul_mem hb hm
    rw [show a * (w ^ m * x) = w ^ m * ((a + w * b) * x) - b * (w ^ (m + 1) * x) by
      rw [pow_succ]; ring]
    exact (U).sub_mem h₁ h₂

omit [IsUniformAddGroup R] in
include hw in
lemma reflect (hw' : w ∈ U) {a b : R} (ha : ∀ x, a * x ∈ U → x ∈ U)
    (hb : b ∈ U) (n : ℕ) (x : R)
    (h : (a + w * b) * x ∈ w ^ n • (U : Set R)) : x ∈ w ^ n • (U : Set R) := by
  obtain ⟨y, hy, he⟩ := h
  let h₀ := hw.isUnit.pow n
  let z := (↑h₀.unit⁻¹ : R) * x
  have hz : w ^ n * z = x := by unfold z; rw [← mul_assoc, h₀.mul_val_inv, one_mul]
  refine ⟨z, detect P hw hw' ha hb z ?_, hz⟩
  have hl : (a + w * b) * z = y := by
    apply h₀.mul_right_inj.mp
    rw [mul_left_comm, hz]
    exact he.symm
  rwa [hl]

include hw in
theorem regular (hw' : w ∈ U) {a b : R} (ha : ∀ x, a * x ∈ U → x ∈ U)
    (hb : b ∈ U) : IsRegular (↑(a + w * b) : Completion R) := by
  let c := a + w * b
  have hk (x : Completion R) (hx : (c : Completion R) * x = 0) : x = 0 := by
    let F := comap ((↑) : R → Completion R) (𝓝 x)
    have : F.NeBot := Completion.isDenseInducing_coe.comap_nhds_neBot x
    have ht : Tendsto ((↑) : R → Completion R) F (𝓝 x) := tendsto_comap
    have hc : Tendsto (fun y : R ↦ c * y) F (𝓝 0) := by
      apply (Completion.isUniformInducing_coe R).isInducing.tendsto_nhds_iff.mpr
      change Tendsto (fun y : R ↦ (↑(c * y) : Completion R)) F (𝓝 (↑(0 : R) : Completion R))
      simp only [Completion.coe_mul, Completion.coe_zero]
      simpa only [hx] using ht.const_mul (c : Completion R)
    have hz : Tendsto (fun y : R ↦ y) F (𝓝 0) := by
      apply (hw.hasBasis_nhds_zero P).tendsto_right_iff.mpr
      intro n _
      exact (hc.eventually ((hw.hasBasis_nhds_zero P).mem_of_mem (i := n) trivial)).mono
        (fun y hy ↦ reflect P hw hw' ha hb n y hy)
    have hz' : Tendsto ((↑) : R → Completion R) F (𝓝 0) := by
      simpa only [Function.comp_def, Completion.coe_zero] using
        (Completion.continuous_coe R).continuousAt.tendsto.comp hz
    exact tendsto_nhds_unique ht hz'
  have h : IsLeftRegular (↑c : Completion R) := by
    intro x y hxy
    dsimp only at hxy
    exact sub_eq_zero.mp (hk _ (by rw [mul_sub, hxy, sub_self]))
  exact ⟨h, fun x y he ↦ h (by dsimp only; rw [mul_comm _ x, mul_comm _ y]; exact he)⟩

end Deform
end ScottishTwenty.Image
end
