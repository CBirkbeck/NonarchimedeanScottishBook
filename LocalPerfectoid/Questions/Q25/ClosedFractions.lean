module
public import LocalPerfectoid.Questions.Q25.SectionUnits
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-! # Inverting denominators in the closure of finite-stage sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

open Filter

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
    [IsUniform D] (s : Set D)

theorem closure_inv (hi : ∀ a ∈ s, ∀ h : IsUnit a, (↑h.unit⁻¹ : D) ∈ s)
    {a : D} (ha : a ∈ closure s) (hu : IsUnit a) : (↑hu.unit⁻¹ : D) ∈ closure s := by
  let d : D := ↑hu.unit⁻¹
  have hd : a * d = 1 := hu.mul_val_inv
  rw [mem_closure_iff]
  intro O hO hdo
  have h₀ : {z : D | z * d + d ∈ O} ∈ 𝓝 (0 : D) := by
    exact (hO.preimage (show Continuous (fun z ↦ z * d + d) by fun_prop)).mem_nhds
      (show 0 * d + d ∈ O by simpa only [zero_mul, zero_add] using hdo)
  obtain ⟨V, hV, hm⟩ := Huber.isBounded_iff.mp (IsUniform.isBounded_powerBoundedSubring
    (A := D)) _ h₀
  let R := powerBoundedSubring D
  let ψ := fun x : D ↦ 1 - x * d
  have hψ : Tendsto ψ (𝓝 a) (𝓝 0) := by
    have h : ψ a = 0 := by rw [show ψ a = 1 - a * d from rfl, hd, sub_self]
    exact h ▸ (show Continuous ψ by unfold ψ; fun_prop).continuousAt
  have hnil : {x : D | IsTopologicallyNilpotent x} ∈ 𝓝 (0 : D) :=
    isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero
  obtain ⟨x, ⟨hx, hx', hxR⟩, hs⟩ := mem_closure_iff_nhds.mp ha _
    (hψ (inter_mem hV (inter_mem hnil ((isOpen_powerBoundedSubring D).mem_nhds (zero_mem R)))))
  let e := ψ x
  have hn : IsTopologicallyNilpotent e := hx'
  let t := ∑' n : ℕ, e ^ n
  have ht : (1 - e) * t = 1 := hn.summable_pow.one_sub_mul_tsum_pow
  have ht' : t ∈ R := by
    have hc : IsClosed (R : Set D) := R.toAddSubgroup.isClosed_of_isOpen
      (isOpen_powerBoundedSubring _)
    exact hc.mem_of_tendsto hn.summable_pow.hasSum
      (Eventually.of_forall fun J ↦ R.sum_mem fun i _ ↦ R.pow_mem hxR i)
  have he : 1 - e = x * d := sub_sub_cancel _ _
  have hxt : x * (t * d) = 1 := by rw [mul_comm t, ← mul_assoc, ← he, ht]
  have hu' : IsUnit x := IsUnit.of_mul_eq_one _ hxt
  refine ⟨t * d, ?_, ?_⟩
  · have h := hm ⟨e, hx, t, ht', rfl⟩
    change e * t * d + d ∈ O at h
    rw [sub_mul, one_mul] at ht
    rw [show e * t * d + d = t * d by linear_combination -d * ht] at h
    exact h
  · rw [show t * d = (↑hu'.unit⁻¹ : D) by apply hu'.mul_left_cancel; rw [hxt, hu'.mul_val_inv]]
    exact hi x hs hu'

theorem dense_of_fractions {A : Type} [CommRing A] (u : A →+* D)
    (hd : Dense {x : D | ∃ a b : A, IsUnit (u b) ∧ x * u b = u a})
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s)
    (hi : ∀ a ∈ s, ∀ h : IsUnit a, (↑h.unit⁻¹ : D) ∈ s)
    (h : ∀ a, u a ∈ closure s) : Dense s := by
  intro x
  apply closure_minimal _ isClosed_closure (hd x)
  rintro y ⟨a, b, hb, he⟩
  have hh : y = u a * (↑hb.unit⁻¹ : D) := by rw [← he, mul_assoc, hb.mul_val_inv, mul_one]
  rw [hh]
  apply closure_minimal _ (isClosed_closure.preimage (continuous_id.mul continuous_const)) (h a)
  intro z hz
  apply closure_minimal _ (isClosed_closure.preimage (continuous_const.mul continuous_id))
    (closure_inv s hi (h b) hb)
  exact fun t ht ↦ subset_closure (hm z hz t ht)

end ScottishTwentyFive.Eventual.Rigid
end
