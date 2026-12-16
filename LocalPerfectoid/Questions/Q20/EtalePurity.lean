module
public import LocalPerfectoid.Questions.Q20.ScalarDescent
public import LocalPerfectoid.Questions.Q20.CoverEmbedding
public import LocalPerfectoid.Questions.Q20.AfterSplitting
public import LocalPerfectoid.Questions.Q20.ListCover
public import LocalPerfectoid.Questions.Q20.FiniteUniform
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-! # Finite étale perfectoid ascent from simultaneous André covers -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function TensorProduct Shell Topology
open scoped nonZeroDivisors

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

/-- A finite splitting test with adically faithfully flat covers on
integral rings suffices for perfectoid ascent for every finite étale algebra.
The test and conclusion allow mixed characteristic and p-torsion. -/
theorem etale_ascent_of_cover {p : ℕ} [Fact p.Prime] (H : ListCover p)
    (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsModuleTopology A B] :
    IsPerfectoidTateRing p B := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  have : IsUniform B := IsUniform.of_isModuleTopology_of_etale (A := A)
  obtain ⟨F,hF,hafter⟩ := after_splitting p A B
  obtain ⟨u⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let R := powerBoundedSubring A
  let π := u.rootPB 0
  have hπ : IsPseudoUniformizer (π:A) := by
    simpa only [π,u.coe_rootPB] using u.isPseudoUniformizer_root_zero
  have hr : π ∈ (↥R)⁰ :=
    mem_nonZeroDivisors_of_injective R.subtype_injective hπ.isUnit.mem_nonZeroDivisors
  have hd := u.rootPB_pow_dvd 0
  have hφ := (isRingOfIntegralElements_powerBoundedSubring A).bijective_frobeniusModPow hπ hd
  obtain ⟨C,_,_,hf,hrC,_,⟨hdC,hφC⟩,hC⟩ :=
    H R π hr hd hφ u.rootPB u.rootPB_succ_pow rfl F hF
  let δ := algebraMap R C π
  let S := Localization.Away δ
  let : UniformSpace S := awayUniformSpace δ S
  let : IsUniformAddGroup S := isUniformAddGroup_awayUniformSpace (π := δ)
  let : IsTopologicalRing S := isTopologicalRing_awayTopology (π := δ)
  have hb := hasBasis_nhds_zero_awayTopology (π := δ) (A := S)
  have : IsTateRing S := isTateRing_of_hasBasis hb
  have : CompleteSpace S := completeSpace_of_hasBasis hb hrC
  have : T2Space S := t2Space_of_hasBasis hb hrC
  have : IsPerfectoidTateRing p S := isPerfectoidTateRing_of_bijective_frobeniusModPow hb hrC hφC
  have : IsUniform S := IsPerfectoidTateRing.isUniform p
  obtain ⟨f,hi,hf'⟩ := cover_embedding hπ hf hrC S hb
  let := f.toAlgebra
  have hs : ∀ g ∈ F, (g.map ((algebraMap A S).comp R.subtype)).Splits := by
    have hc : (algebraMap A S).comp R.subtype = (algebraMap C S).comp (algebraMap R C) :=
      RingHom.ext hf'
    intro g hg
    rw [hc,←Polynomial.map_map]
    exact (hC g hg).map _
  let := finiteUniform S (S ⊗[A] B)
  obtain ⟨hg,hr',hm,ht,h₂,hc,_⟩ := finite_properties S (S ⊗[A] B)
  obtain ⟨hE,hiE⟩ := hafter S hi hs
  exact descend_perfectoid (continuous_algebraMap A B) hiE (fun r ↦ (hf' r).symm)
    (isOpen_range_algebraMap_of_hasBasis hb) π (u.rootPB 1) hπ
    (by simpa only [u.coe_rootPB] using u.isPseudoUniformizer_root 1)
    (u.rootPB_succ_pow 0) hd hrC hf hdC hφC

end ScottishTwenty.Purity
end
