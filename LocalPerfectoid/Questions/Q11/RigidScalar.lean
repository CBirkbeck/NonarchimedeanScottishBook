module

public import LocalPerfectoid.Questions.Q11.RigidSections

/-! # Extension of scalars on sections of a pasted atlas

Equip analytic sections on a Laurent chart with their affinoid topology
and scalar action via their canonical Laurent presentation.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Analytic

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]
    {A B R S : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [TopologicalSpace A] [TopologicalSpace B] [Algebra K A] [Algebra L B]

abbrev sectionTopology (e : A ≃+* R) : TopologicalSpace R :=
  TopologicalSpace.induced e.symm ‹_›

abbrev sectionAlgebra (K : Type) [NontriviallyNormedField K] [Algebra K A] (e : A ≃+* R) :
    Algebra K R := (e.toRingHom.comp (algebraMap K A)).toAlgebra

theorem transport {f : A →+* B} (hf : IsBaseChange K L f) (e : A ≃+* R) (d : B ≃+* S) :
    let := sectionTopology e
    let := sectionTopology d
    let := sectionAlgebra K e
    let := sectionAlgebra L d
    IsBaseChange K L (d.toRingHom.comp (f.comp e.symm.toRingHom)) := by
  let := sectionTopology e
  let := sectionTopology d
  let := sectionAlgebra K e
  let := sectionAlgebra L d
  have he : Continuous e := continuous_induced_rng.mpr
    (by simp only [Function.comp_def, RingEquiv.symm_apply_apply]; exact continuous_id)
  have hd : Continuous d := continuous_induced_rng.mpr
    (by simp only [Function.comp_def, RingEquiv.symm_apply_apply]; exact continuous_id)
  have hc : Continuous e.symm := continuous_induced_dom
  have hd' : Continuous d.symm := continuous_induced_dom
  refine ⟨hd.comp (hf.continuous.comp hc), ?_, ?_⟩
  · intro c
    change d (f (e.symm (e (algebraMap K A c)))) = d (algebraMap L B (algebraMap K L c))
    rw [e.symm_apply_apply, hf.commutes]
  · intro T _ _ _ _ g hg hk
    obtain ⟨b, ⟨hb, hbc, hbf⟩, hu⟩ := hf.universal T (g.comp e.toRingHom) (hg.comp he) hk
    refine ⟨b.comp d.symm.toRingHom, ⟨hb.comp hd', ?_, ?_⟩, ?_⟩
    · intro c
      change b (d.symm (d (algebraMap L B c))) = _
      rw [d.symm_apply_apply, hbc]
    · refine RingHom.ext fun x ↦ ?_
      change b (d.symm (d (f (e.symm x)))) = g x
      rw [d.symm_apply_apply]
      simpa using DFunLike.congr_fun hbf (e.symm x)
    · rintro m ⟨hm, hmc, hmf⟩
      have hmb : m.comp d.toRingHom = b := by
        refine hu _ ⟨hm.comp hd, hmc, RingHom.ext fun x ↦ ?_⟩
        simpa using DFunLike.congr_fun hmf (e x)
      refine RingHom.ext fun y ↦ ?_
      simpa using DFunLike.congr_fun hmb (d.symm y)

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L]
    {d : ℕ} (C : ℕ → Chart K d) (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra K L] {D : Chart K d}

/-- Actual sections over a chart or an overlap satisfy the universal property
against every complete ultrametric normed algebra over the enlarged field. -/
theorem sectionExtension_isBaseChange (hD : covered C D)
    (hD' : covered (enlarged C L) (D.baseChange L)) :
    let := sectionTopology (chartSections C (D := D) hD)
    let := sectionTopology (chartSections (enlarged C L) (D := D.baseChange L) hD')
    let := sectionAlgebra K (chartSections C (D := D) hD)
    let := sectionAlgebra L (chartSections (enlarged C L) (D := D.baseChange L) hD')
    IsBaseChange K L (sectionExtension C L hD hD') :=
  transport (D.extend_isBaseChange L) (chartSections C (D := D) hD)
  (chartSections (enlarged C L) (D := D.baseChange L) hD')

omit [CompleteSpace K] in
theorem covered_chart (i : ℕ) : covered C (C i) := ⟨i, Set.Subset.rfl⟩

omit [CompleteSpace K] in
theorem covered_overlap (i j : ℕ) : covered C ((C i).inter (C j)) :=
  ⟨i, by rw [Chart.points_inter]; exact Set.inter_subset_left⟩

omit [CompleteSpace K] [CompleteSpace L] in
theorem covered_overlap_enlarged (i j : ℕ) :
    covered (enlarged C L) (((C i).inter (C j)).baseChange L) := by
  rw [Chart.baseChange_inter]
  exact covered_overlap (enlarged C L) i j

end ScottishEleven.Analytic
end
