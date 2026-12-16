module
public import LocalPerfectoid.Questions.Q20.CompletedCover

/-! # Completion of the subgroup-fixed base inside the ambient completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {A B C D : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]
    {w : powerBoundedSubring A}

section
variable [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    (hw : IsPseudoUniformizer (w:A))
    (hb : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))
    (hc : (𝓝 (0:C)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter C w) C n : Set C))

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
include hw hb hc in
theorem inducing (j : C →ₐ[A] B) (hi : Injective j) : IsUniformInducing j := by
  refine AddMonoidHom.isUniformInducing_of_isInducing
    (IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_)
  apply hc.eq_of_same_basis
  refine (hb.comap j).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
  ext x
  change j x ∈ awayNhd (parameter B w) B n ↔ x ∈ awayNhd (parameter C w) C n
  rw [Envelope.mem_nhd, Envelope.mem_nhd]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := ((hw.isUnit.map (algebraMap A C)).pow n).dvd (a := x)
    rw [ha, map_mul, map_pow, j.commutes] at hb
    have he := ((hw.isUnit.map (algebraMap A B)).pow n).mul_right_inj.mp hb
    have hm : IsIntegral (powerBoundedSubring A) a := by
      apply RingHom.IsIntegralElem.of_map (show Injective j.toRingHom from hi)
      have ht : j.toRingHom.comp (algebraMap (powerBoundedSubring A) C) =
          algebraMap (powerBoundedSubring A) B := RingHom.ext (fun a ↦ j.commutes a.val)
      rw [ht]
      change IsIntegral (powerBoundedSubring A) (j a)
      rw [← he]; exact b.property
    exact ⟨⟨a,hm⟩,ha.symm⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨j a.val,(show IsIntegral (powerBoundedSubring A) a.val from a.property).map
      (j.restrictScalars (powerBoundedSubring A))⟩,?_⟩
    rw [map_mul,map_pow,j.commutes]

end

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [CompleteSpace D] [T2Space D]

set_option maxHeartbeats 800000 in
theorem extend_base [Algebra.IsIntegral A C] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] (hw : IsPseudoUniformizer (w:A))
    (hb : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))
    (f : B →ₐ[A] D) (hf : IsUniformInducing f) (j : C →ₐ[A] B) (hj : Injective j)
    (hi : Injective (algebraMap A C)) (hc : PerfectoidCompletion C w p hw) :
    ∃ (K : Type) (_ : CommRing K) (_ : UniformSpace K) (_ : IsUniformAddGroup K)
      (_ : IsTopologicalRing K) (_ : IsTateRing K) (_ : CompleteSpace K) (_ : T2Space K)
      (_ : IsPerfectoidTateRing p K) (_ : Algebra A K) (i : C →ₐ[A] K) (k : K →ₐ[A] D),
      IsEmbedding (algebraMap A K) ∧ DenseRange i ∧ IsClosedEmbedding k ∧
      ∀ c, k (i c) = f (j c) := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize C w hw
  let : UniformSpace C := awayUniformSpace (parameter C w) C
  let : IsUniformAddGroup C := isUniformAddGroup_awayUniformSpace (π := parameter C w)
  let : IsTopologicalRing C := isTopologicalRing_awayTopology (π := parameter C w)
  have h₀ := hasBasis_nhds_zero_awayTopology (π := parameter C w) (A := C)
  let : IsTateRing C := isTateRing_of_hasBasis h₀
  have ht : IsPerfectoidTateRing p (Completion C) := hc.2
  let a := (Completion.coeRingHom : C →+* Completion C).comp (algebraMap A C)
  let _ := a.toAlgebra
  have ha : IsClosedEmbedding (algebraMap A (Completion C)) := Envelope.closed hw h₀ hi
  let i : C →ₐ[A] Completion C := {Completion.coeRingHom with commutes' := fun _ ↦ rfl}
  let g := f.comp j
  have hg : IsUniformInducing g := hf.comp (inducing hw hb h₀ j hj)
  let m := Completion.extensionHom g.toRingHom hg.isInducing.continuous
  have he (x : C) : m (i x) = g x := Completion.extensionHom_coe _ _ _
  let k : Completion C →ₐ[A] D := {m with
    commutes' := fun x ↦ (he (algebraMap A C x)).trans (g.commutes x) }
  have hk : IsClosedEmbedding k :=
    (Completion.isUniformInducing_extension hg).isUniformEmbedding.isClosedEmbedding
  exact ⟨Completion C,_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ht,a.toAlgebra,i,k,ha.isEmbedding,Completion.denseRange_coe,hk,he⟩

end ScottishTwenty.Solvable
end
