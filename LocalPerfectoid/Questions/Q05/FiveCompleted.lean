module

public import LocalPerfectoid.Questions.Q05.FiveIntegral

@[expose] public section
namespace ScottishFive.TateModel
open scoped nonZeroDivisors Pointwise
open TauCeti.Huber UniformSpace Topology Filter
noncomputable section

variable (p : ℕ) (H : Type*) [CommRing H]

theorem exists_completed_localization (hp : (p : H) ∈ nonZeroDivisors H)
    {C : Type*} [CommRing C] (e : AdicCompletion (Ideal.span {(p:H)}) H ≃+* C) :
    ∃ _ : Algebra C (Completion (TateModel p H)),
      IsLocalization.Away (p:C) (Completion (TateModel p H)) ∧
      (𝓝 (0 : Completion (TateModel p H))).HasBasis (fun _ : ℕ ↦ True)
        (fun n ↦ (awayNhd (p:C) (Completion (TateModel p H)) n : Set _)) := by
  obtain ⟨d,-⟩ := exists_baseEquiv p H hp
  let P := (pair p H).completion
  let r : C ≃+* P.ringOfDefinition := e.symm.trans d
  let f : C →+* Completion (TateModel p H) := P.ringOfDefinition.subtype.comp r.toRingHom
  let _ := f.toAlgebra
  have hπ : IsPseudoUniformizer (algebraMap C (Completion (TateModel p H)) (p:C)) := by
    have h := (isPseudoUniformizer_algebraMap_of_hasBasis (basis p H)).map
      (φ := Completion.coeRingHom) (Completion.continuous_coe _)
    rw [map_natCast, map_natCast] at h
    rwa [map_natCast]
  refine ⟨inferInstance, IsLocalization.Away.mk _ hπ.isUnit ?_ ?_, ?_⟩
  · intro z
    have hz : Tendsto (fun n : ℕ ↦ z * (f (p:C)) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun n : ℕ ↦ (f (p:C)) ^ n) atTop (𝓝 0) from
          hπ.isTopologicallyNilpotent).const_mul z
    obtain ⟨n, hn⟩ := (hz.eventually
      (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)).exists
    obtain ⟨a,ha⟩ := r.surjective ⟨_,hn⟩
    exact ⟨n,a,congrArg Subtype.val ha.symm⟩
  · intro a b h
    exact ⟨0, by rw [r.injective (Subtype.ext h)]⟩
  · refine (hπ.hasBasis_nhds_zero P).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
    ext x
    simp only [SetLike.mem_coe, mem_awayNhd, map_mul, map_pow]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨a,ha⟩ := r.surjective ⟨z,hz⟩
      exact ⟨a,congrArg (fun y ↦ f (p:C) ^ n * y) (congrArg Subtype.val ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,(r a).property,rfl⟩

theorem continuous_of_awayBasis {C A B : Type*}
    [CommRing C] [CommRing A] [CommRing B] [Algebra C A] [Algebra C B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
    {t : C} (hA : (𝓝 (0:A)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd t A n : Set A)))
    (hB : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd t B n : Set B))) (f : A ≃ₐ[C] B) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  refine (hA.tendsto_iff hB).mpr fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩
  obtain ⟨a,rfl⟩ := mem_awayNhd.mp hx
  exact mem_awayNhd.mpr ⟨a, (f.commutes _).symm⟩

/-- Completing the Tate ring agrees with first completing the integral
model and then inverting p, with the topology given by that model. -/
def completedEquiv (hp : (p : H) ∈ nonZeroDivisors H)
    {C : Type*} [CommRing C] (e : AdicCompletion (Ideal.span {(p:H)}) H ≃+* C) :
    Completion (TateModel p H) ≃A[ℤ] TateModel p C := by
  let _ := (exists_completed_localization p H hp e).choose
  have h := (exists_completed_localization p H hp e).choose_spec
  have := h.1
  let f := IsLocalization.algEquiv (Submonoid.powers (p : C)) (Completion (TateModel p H))
    (TateModel p C)
  exact ⟨f.toRingEquiv.toIntAlgEquiv, continuous_of_awayBasis h.2 (basis p C) f,
    continuous_of_awayBasis (basis p C) h.2 f.symm⟩

end
end ScottishFive.TateModel
