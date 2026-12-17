module

public import LocalPerfectoid.Questions.Q11.ElevenMain
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.StrongSite.Basic

/-!
# The scalar extension example in the classical strong G-topology

The independent predicate below uses the covering relation of the strong site
of the ambient affinoid. It has no quantification over candidate lift functors.
-/

@[expose] public section
noncomputable section

open TauCeti

namespace ScottishEleven

universe u
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ}

def Chart.domain (C : Chart K d) : AffinoidSubdomain K (Disc K d) :=
  AffinoidSubdomain.ofMap C.subdomain

/-- The charts form an admissible covering of a strong open in the ambient polydisc. -/
def StrongCover (C : ℕ → Chart K d) : Prop :=
  letI : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  ∃ U : StrongAdmissibleOpen K (Disc K d),
    StrongAdmissibleOpen.strongGTopology.Covers U
      (Set.range fun n ↦ (C n).domain.toStrongAdmissibleOpen)

private theorem refined_of_test {C : ℕ → Chart K d} (h : AffinoidTest C) :
    IsAffinoidTestRefined K (⋃ n, (C n).points) (Set.range fun n ↦ (C n).points) := by
  classical
  rw [isAffinoidTestRefined_iff]
  intro B _ _ hB φ hφ
  obtain ⟨N, hN⟩ := h B hB φ (fun x ↦ Set.mem_iUnion.mp (hφ ⟨x, rfl⟩))
  have hex (n : ℕ) : ∃ W : AffinoidSubdomain K B,
      (W : Set (MaximalSpectrum B)) = hB.maximalSpectrumComap φ ⁻¹' (C n).points := by
    obtain ⟨D, _, _, ψ, hψ⟩ := (C n).subdomain.exists_preimage isAffinoidAlgebra_tate hB φ
    exact ⟨AffinoidSubdomain.ofMap hψ, AffinoidSubdomain.coe_ofMap hψ⟩
  choose W hW using hex
  refine ⟨W '' Set.Iic N, (Set.finite_Iic N).image W, Set.eq_univ_of_forall ?_, ?_⟩
  · intro x
    obtain ⟨n, hn, hx⟩ := hN x
    exact Set.mem_sUnion.mpr ⟨_, ⟨W n, ⟨n, hn, rfl⟩, rfl⟩, (hW n).ge hx⟩
  · rintro _ ⟨n, _, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, (hW n).le⟩

/-- The comparison is valid for every countable Laurent atlas and every dimension. -/
theorem isOpenImmersion_iff_strongCover (C : ℕ → Chart K d) :
    IsOpenImmersion C ↔ StrongCover C := by
  classical
  let : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  rw [isOpenImmersion_iff]
  constructor
  · intro h
    have hr := refined_of_test h
    let U : StrongAdmissibleOpen K (Disc K d) :=
      ⟨⋃ n, (C n).points, Set.range (fun n ↦ (C n).domain), by
        rw [← Set.range_comp', Set.sUnion_range]
        simp only [Chart.domain, AffinoidSubdomain.coe_ofMap], by
        rw [← Set.range_comp']
        simpa only [Chart.domain, AffinoidSubdomain.coe_ofMap] using hr⟩
    refine ⟨U, StrongAdmissibleOpen.strongGTopology_covers_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩ x hx
      exact Set.mem_iUnion.mpr ⟨n, by simpa only [AffinoidSubdomain.mem_toStrongAdmissibleOpen,
        Chart.domain, AffinoidSubdomain.mem_ofMap] using hx⟩
    · rw [← Set.range_comp']
      simp only [AffinoidSubdomain.coe_toStrongAdmissibleOpen, Chart.domain,
        AffinoidSubdomain.coe_ofMap]
      exact hr
  · rintro ⟨U, hU⟩ B _ _ hB φ hφ
    obtain ⟨hle, hr⟩ := StrongAdmissibleOpen.strongGTopology_covers_iff.mp hU
    have hsub : Set.range (hB.maximalSpectrumComap φ) ⊆ (U : Set _) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := hφ x
      apply hle _ ⟨n, rfl⟩
      simpa only [AffinoidSubdomain.mem_toStrongAdmissibleOpen, Chart.domain,
        AffinoidSubdomain.mem_ofMap] using hn
    obtain ⟨R, hfin, hcov, hR⟩ := (isAffinoidTestRefined_iff.mp hr) hB φ hsub
    have hex (W : AffinoidSubdomain K B) (hW : W ∈ R) :
        ∃ n, ∀ x ∈ W, hB.maximalSpectrumComap φ x ∈ (C n).points := by
      obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, h⟩ := hR W hW
      simp only [AffinoidSubdomain.coe_toStrongAdmissibleOpen, Chart.domain,
        AffinoidSubdomain.coe_ofMap] at h
      exact ⟨n, fun _ hx ↦ h hx⟩
    choose! n hn using hex
    obtain ⟨N, hN⟩ := (hfin.image n).bddAbove
    refine ⟨N, fun x ↦ ?_⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hx⟩ := Set.mem_sUnion.mp
      (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃₀ ((fun W : AffinoidSubdomain K B ↦
        (W : Set (MaximalSpectrum B))) '' R))
    exact ⟨n W, hN ⟨W, hW, rfl⟩, hn W hW x hx⟩

/-- A strong admissible cover before scalar extension, and no strong open
admitting the extended charts as a cover afterwards. -/
theorem problem11_strong :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ StrongCover C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ StrongCover (fun n ↦ (C n).baseChange L) := by
  obtain ⟨K, _, _, _, L, _, _, _, _, C, hK, hC, ho, hb, hL, hs, hn⟩ := problem11
  exact ⟨K, inferInstance, inferInstance, inferInstance, L, inferInstance, inferInstance,
    inferInstance, inferInstance, C, hK, hC, (isOpenImmersion_iff_strongCover C).mp ho,
    hb, hL, hs, fun h ↦ hn ((isOpenImmersion_iff_strongCover _).mpr h)⟩

end ScottishEleven
end
