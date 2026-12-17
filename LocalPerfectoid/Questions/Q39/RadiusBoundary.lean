module
public import LocalPerfectoid.Questions.Q39.StrictNorms
public import LocalPerfectoid.Questions.Q39.RadiusStrong
import TauCeti.RingTheory.Affinoid.FunctionAlgebra

/-! # A finite boundary for a domain given by a Banach quotient at arbitrary radii

The Laurent inclusion is isometric and preserves regular elements.
This permits pulling back the finite spectral family from the strict
affinoid without imposing geometric reducedness or irreducibility.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent
open scoped nonZeroDivisors

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]

theorem Boundary.constant_regular (I : Submodule ℚ ℝ) (x : B) (hx : x ∈ B⁰) :
    c I x ∈ (Series B I)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  have hb := hasSum_proj y
  have hz (j : I) : coeff j y = 0 := by
    apply mem_nonZeroDivisors_iff_left.mp hx
    have hc : Continuous (coeff (A := B) j) := AddMonoidHom.continuous_extension _ _
    have h := (hb.mul_left (c I x)).map (coeff j) hc
    have h' := (hb.map (coeff j) hc).mul_left x
    rw [hy,map_zero] at h
    refine Eq.symm (h.unique (h'.congr_fun (fun i ↦ ?_)))
    symm
    change x * coeff j (term i (coeff i y)) =
      coeff j (term 0 x * term i (coeff i y))
    rw [term_mul,zero_add,term,term,coeff_coe,coeff_coe,cf_mono,cf_mono]
    split <;> simp
  refine hb.unique (hasSum_zero.congr_fun fun i ↦ ?_)
  change term i (coeff i y) = 0
  simp [hz,term,mono_zero]

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K B] {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (π : Disc K r →ₐ[K] B) (hc : Continuous π) (hs : Function.Surjective π)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 90000

include hc hs in
/-- A finite family of multiplicative norms detects both power boundedness
and topological nilpotence at arbitrary polyradius. -/
theorem radius_boundary [IsDomain B] :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (v : ι → MulRingSeminorm B),
      (∀ i, IsNonarchimedean (v i)) ∧ (∀ i x, x ≠ 0 → v i x ≠ 0) ∧
      (∀ x, IsPowerBounded x ↔ ∀ i, v i x ≤ 1) ∧
      (∀ x, IsTopologicallyNilpotent x ↔ ∀ i, v i x < 1) := by
  obtain ⟨I,hI⟩ := (valueSpace K).exists_isCompl
  let := field hI.disjoint
  let := over hI.disjoint B
  let := IsTateRing.of_normedAlgebra K B
  have hA := strict_quotient r hI π hc hs
  have : Nontrivial (Series B I) :=
    nontrivial_of_ne (c I (1 : B)) 0 (norm_pos_iff.mp (by rw [norm_c]; exact norm_pos_iff.mpr one_ne_zero))
  obtain ⟨ι,hi,hn,v,hna,hreg,hv⟩ := Boundary.strict_spectrum hA
  refine ⟨ι,hi,hn,fun i ↦ Boundary.pull (c I) (v i),fun i ↦ Boundary.pull_ultra _ (hna i),?_,?_,?_⟩
  · exact fun i x hx ↦ hreg i _ (Boundary.constant_regular _ x (mem_nonZeroDivisors_of_ne_zero hx))
  · intro x
    have hm : IsPowerBounded x ↔ IsPowerBounded (c I x) := by
      obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
      rw [isPowerBounded_iff,isPowerBounded_iff,hw.isBounded_iff_forall_norm_le,
        (hw.map (c_cont I)).isBounded_iff_forall_norm_le]
      simp only [Set.forall_mem_range,←map_pow,norm_c]
    rw [hm,hA.isPowerBounded_iff_supSeminorm_le_one,hv]
    exact ⟨fun h i ↦ le_trans (le_ciSup (f := fun j ↦ v j (c I x))
      (Set.finite_range _).bddAbove i) h, fun h ↦ ciSup_le h⟩
  intro x
  have hm : IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent (c I x) := by
    unfold IsTopologicallyNilpotent
    apply Iff.trans tendsto_zero_iff_norm_tendsto_zero
    rw [tendsto_zero_iff_norm_tendsto_zero (f := fun m : ℕ ↦ c I x ^ m)]
    simp only [←map_pow,norm_c]
  rw [hm,hA.isTopologicallyNilpotent_iff_supSeminorm_lt_one,hv]
  refine ⟨fun h i ↦ lt_of_le_of_lt (le_ciSup (f := fun j ↦ v j (c I x))
    (Set.finite_range _).bddAbove i) h, fun h ↦ ?_⟩
  obtain ⟨i,he⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ v j (c I x))
  rw [←he]
  exact h i

end ScottishThirtyNine.Charts.Intrinsic
end
