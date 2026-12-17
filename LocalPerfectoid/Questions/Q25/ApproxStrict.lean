module

public import TauCeti.RingTheory.Huber.StrictMorphism
public import LocalPerfectoid.Questions.Q25.FormalFinal
public import LocalPerfectoid.Questions.Q25.ClosureCriterion

/-! # Approximate cancellation modulo high powers of Frobenius -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

/-- Given a finite continuous map between noetherian Tate rings, the
equation h x = φ y can be corrected exactly whenever its error is small.
The size estimate is independent of x and y. -/
theorem nearby {A B : Type} [NormedCommRing A] [CompleteSpace A]
    [IsTateRing A] [IsNoetherianRing A] [NormedCommRing B] [CompleteSpace B]
    (φ : A →+* B) (hc : Continuous φ) (hf : φ.Finite) (h : B)
    (U : Set B) (hu : U ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : B), ∀ x y, h * x - φ y ∈ V → ∃ a b, x - a ∈ U ∧ h * a = φ b := by
  let : Algebra A B := φ.toAlgebra
  have : Module.Finite A B := hf
  have : ContinuousSMul A B := continuousSMul_of_algebraMap A B hc
  let F : B × A →ₗ[A] B :=
    { toFun := fun z ↦ h * z.1 - φ z.2
      map_add' := fun z w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel
      map_smul' := fun c z ↦ by
        change h * (φ c * z.1) - φ (c * z.2) = φ c * (h * z.1 - φ z.2)
        rw [map_mul, mul_sub, mul_left_comm] }
  have ho := (F.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mp
    F.isStrictMap_of_module_finite).isOpenMap
  have hW : Prod.fst ⁻¹' U ∈ 𝓝 (0 : B × A) := continuous_fst.continuousAt.preimage_mem_nhds hu
  have hZ : F.rangeRestrict '' (Prod.fst ⁻¹' U) ∈ 𝓝 (0 : F.range) := by
    simpa only [map_zero] using ho.image_mem_nhds hW
  rw [IsInducing.subtypeVal.nhds_eq_comap] at hZ
  obtain ⟨V, hV, hv⟩ := Filter.mem_comap.mp hZ
  refine ⟨V, hV, fun x y hxy ↦ ?_⟩
  obtain ⟨⟨a, b⟩, ha, he⟩ := hv (show F.rangeRestrict (x, y) ∈ Subtype.val ⁻¹' V from hxy)
  have heq : h * a - φ b = h * x - φ y := congrArg Subtype.val he
  refine ⟨x - a, y - b, by rw [sub_sub_cancel]; exact ha, ?_⟩
  rw [mul_sub, map_sub]
  rw [show h * x - h * a = (h * x - φ y) - (h * a - φ b) + (φ y - φ b) by
    abel, heq, sub_self, zero_add]

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsReduced A] (hA : IsAffinoidAlgebra K A) (p : ℕ) [Fact p.Prime] [CharP A p]

include hA in
theorem cancel (e : ℕ) (hf : (iterateFrobenius A p e).Finite) (h : A)
    (hr : ∀ x y, h * x = y ^ (p ^ e) → ∃ z, x = z ^ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, supSeminorm K (h * x - y ^ (p ^ e)) < ε →
      ∃ z, supSeminorm K (x - z ^ p) ≤ δ := by
  have := IsTateRing.of_normedAlgebra K A
  have := hA.isNoetherianRing
  have hc : Continuous (iterateFrobenius A p e) := by
    change Continuous (fun x : A ↦ x ^ (p ^ e))
    fun_prop
  obtain ⟨V, hV, hv⟩ := nearby (iterateFrobenius A p e) hc hf h _ (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨C, hC, hc'⟩ := hA.exists_norm_le_mul_supSeminorm
  refine ⟨r / C, div_pos hr' hC, fun x y hxy ↦ ?_⟩
  have hn : h * x - y ^ (p ^ e) ∈ Metric.ball (0 : A) r := by
    rw [mem_ball_zero_iff]
    apply (hc' _).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hxy
  obtain ⟨a, b, ha, he⟩ := hv x y (hb hn)
  obtain ⟨z, rfl⟩ := hr a b he
  exact ⟨z, (hA.supSeminorm_le_norm _).trans (mem_ball_zero_iff.mp ha).le⟩

end ScottishTwentyFive.Eventual.EqualChar
end
