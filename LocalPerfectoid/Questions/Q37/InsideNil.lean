module

public import LocalPerfectoid.Questions.Q37.InsideBound
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! Detecting a nonzero nilpotent in an actual rational chart. -/

@[expose] public section
noncomputable section
namespace ScottishThirtySeven.Ramified

open TauCeti TauCeti.Huber Filter Topology UniformSpace ScottishTwenty.Shell

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [T2Space A] [CompleteSpace A]
  [IsStronglyNoetherian A] [IsUniform A]

/-- Compatible approximations produce a nilpotent. Reduction modulo the
numerator detects it, even though the chart need not be uniform. -/
theorem nil_inside {B : Type} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T2Space B]
    (u : Aˣ) (hu : IsTopologicallyNilpotent (u : A)) (x y : A)
    (j : A →+* B) (hj : Inside (x * ↑u⁻¹) j)
    (hxy : ¬ x ∣ y) (m : ℕ) (hm : m ≠ 0) (a : ℕ → A)
    (h : ∀ n : ℕ, ∃ b : A, IsPowerBounded b ∧ (y - x * a n) ^ m = (x ^ n) ^ m * b)
    (ha : ∀ n : ℕ, ∃ c : A, IsPowerBounded c ∧ a (n + 1) - a n = x ^ n * c) :
    ∃ z : B, z ≠ 0 ∧ z ^ m = 0 := by
  have hx : Tendsto (fun n : ℕ ↦ j x ^ n) atTop (𝓝 0) := by
    have hx := hj.2.1.isTopologicallyNilpotent_mul (hu.map hj.1)
    rwa [← map_mul, mul_assoc, Units.inv_mul, mul_one] at hx
  have hb := IsUniform.isBounded_powerBoundedSubring.image_of_isTateRing hj.1.continuousAt
  have hlim : ∃ z : B, Tendsto (fun n ↦ j (a n)) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    choose c hc he using ha
    change Tendsto (fun n ↦ j (a (n + 1)) - j (a n)) atTop (𝓝 0)
    simp_rw [← map_sub, he, map_mul, map_pow]
    exact hb.tendsto_mul hx (Eventually.of_forall fun n ↦
      ⟨c n, mem_powerBoundedSubring.mpr (hc n), rfl⟩)
  obtain ⟨z, hz⟩ := hlim
  refine ⟨j y - j x * z, ?_, ?_⟩
  · let I : Ideal A := Ideal.span {x}
    have : IsNoetherianType A := isNoetherianType_iff_isStronglyNoetherian.mpr inferInstance
    let _ : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
    obtain ⟨hc, ht⟩ := IsNoetherianType.completeSpace_quotient I
    have hx : Ideal.Quotient.mk I x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨k, ⟨_, he⟩, _⟩ := hj.2.2 (A ⧸ I) (Ideal.Quotient.mk I)
      (QuotientRing.isOpenQuotientMap_mk I).continuous (by
        rw [map_mul, hx, zero_mul]; exact isPowerBounded_zero)
    intro hy
    apply hxy
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hk := congrArg k (sub_eq_zero.mp hy)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply k j x, he, hx, zero_mul] at hk
  · have hl : Tendsto (fun n ↦ j ((y - x * a n) ^ m)) atTop (𝓝 ((j y - j x * z) ^ m)) := by
      simp_rw [map_pow, map_sub, map_mul]
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)).pow _
    choose b hp he using h
    apply tendsto_nhds_unique hl
    have hxm := hx.pow m
    rw [zero_pow hm] at hxm
    simp_rw [he, map_mul, map_pow]
    exact hb.tendsto_mul hxm (Eventually.of_forall fun n ↦
      ⟨b n, mem_powerBoundedSubring.mpr (hp n), rfl⟩)

end ScottishThirtySeven.Ramified
