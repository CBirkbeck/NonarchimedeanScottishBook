module

public import LocalPerfectoid.Questions.Q11.RigidAtlas

/-! # Comparison of open immersion in the two descriptions -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (C : ℕ → Chart K d)

local instance discAff : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩

theorem open_test (h : OpenImmersion (incl C)) : AffinoidTest C := by
  obtain ⟨V, hV⟩ := h.2 (disc K d) (AlgHom.id K _)
  have e {B : Type} [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
      (φ : Disc K d →ₐ[K] B) : Lifts C φ ↔ Set.range (hB.maximalSpectrumComap φ) ⊆
        (V : Set (MaximalSpectrum (disc K d))) :=
    (incl_range C (of hB) φ).symm.trans (hV (of hB) φ)
  intro B _ _ hB φ hφ
  apply (lifts_iff hB).mp
  apply (e hB φ).mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := hφ x
  have h := (e (C i).subdomain.isAffinoidAlgebra _).mp (lifts_chart C i)
  rw [(C i).subdomain.range_maximalSpectrumComap isAffinoidAlgebra_tate] at h
  exact h hi

theorem open_of_test (h : AffinoidTest C) : OpenImmersion (incl C) := by
  obtain ⟨V, hV⟩ := (isOpenImmersion_iff_strongCover C).mp (isOpenImmersion_iff.mpr h)
  have hv : (V : Set (MaximalSpectrum (Disc K d))) = ⋃ i, (C i).points := by
    have e := StrongAdmissibleOpen.strongGTopology.union_eq hV
    rw [← Set.range_comp', Set.sUnion_range] at e
    simpa only [Function.comp_def, StrongAdmissibleOpen.setEmbedding_apply,
      coe_toStrongAdmissibleOpen, Chart.domain, coe_ofMap] using e.symm
  refine ⟨incl_inj C, fun A y ↦ ⟨V.comap y, fun B φ ↦ ?_⟩⟩
  let ψ : Disc K d →ₐ[K] A := y
  refine (incl_range C B (φ.comp ψ)).trans ?_
  change _ ↔ Set.range (B.aff.maximalSpectrumComap φ) ⊆ (V.comap ψ : Set _)
  rw [lifts_iff B.aff, StrongAdmissibleOpen.coe_comap, hv, A.aff.maximalSpectrumComap_comp B.aff,
    Set.range_subset_iff]
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨N, hN⟩ x
    obtain ⟨n, _, hn⟩ := hN x
    exact ⟨n, hn⟩
  · intro h'
    rw [← A.aff.maximalSpectrumComap_comp B.aff]
    apply h _ B.aff (φ.comp ψ)
    rw [A.aff.maximalSpectrumComap_comp B.aff]
    exact h'

theorem open_iff : Space.IsOpenImmersion (morphism C) ↔ IsOpenImmersion C :=
  ⟨fun h ↦ isOpenImmersion_iff.mpr (open_test C h),
    fun h ↦ open_of_test C (isOpenImmersion_iff.mp h)⟩

/-- Comparison with the actual pasted strong G-space with its analytic sheaf. -/
theorem open_iff_analytic : Space.IsOpenImmersion (morphism C) ↔ AnalyticOpenEmbedding C :=
  (open_iff C).trans ((openImmersion_iff_embedding C).trans (analyticOpenEmbedding_iff C).symm)

end ScottishEleven.Rigid
end
