module
public import LocalPerfectoid.Questions.Q20.SwanDense
public import LocalPerfectoid.Questions.Q20.FibreExtension
public import TauCeti.RingTheory.Huber.Subring

/-! # The closed image of a perfectoid ring contains subintegral extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (f : A →+* B) (hf : Continuous f)
local notation "T" => f.range.topologicalClosure

include p hf in
theorem closed_swan : SwanSeminormal (T) := by
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let u := Units.map f.toMonoidHom hw.isUnit.unit
  have h : IsPseudoUniformizer (u : B) := hw.map hf
  have hmem (x : A) : f x ∈ T := Subring.le_topologicalClosure _ ⟨x, rfl⟩
  have hm : (u : B) ∈ T := hmem w
  have : IsTateRing (T) := (T).isTateRing_of_isPseudoUniformizer u h hm
    (hmem (↑hw.isUnit.unit⁻¹))
  have : IsUniform (T) := by
    apply isUniform_iff_isBounded_powerBoundedSubring.mpr
    rw [(T).powerBoundedSubring_eq_comap h hm]
    exact (T).isBounded_preimage_subtype IsUniform.isBounded_powerBoundedSubring
  have : CompleteSpace (T) := f.range.isClosed_topologicalClosure.completeSpace_coe
  let g := f.codRestrict (T) hmem
  have hd : DenseRange g := by
    intro x
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact x.property
  have := dense p g (hf.subtype_mk hmem) hd
  exact Laurent.perfectoid_swan (p := p)

include p hf in
/-- It suffices to hit the smaller ring on a dense subintegral presentation. -/
theorem dense_subintegral {C D : Type} [CommRing C] [CommRing D] {j : C →+* D}
    (h : Subintegral j) (i : D →+* B) (hi : DenseRange i)
    (he : ∀ c, i (j c) ∈ T) : DenseRange f := by
  let r := (i.comp j).codRestrict (T) he
  obtain ⟨k, hk, _⟩ := h.lift (closed_swan p f hf) r
  have : IsReduced B := IsUniform.isReduced
  have e : (T).subtype.comp k = i :=
    h.unique _ _ (fun c ↦ congrArg Subtype.val (DFunLike.congr_fun hk c))
  intro x
  have hh : Set.range i ⊆ (T : Set B) := by
    rintro _ ⟨d, rfl⟩
    rw [← e]
    exact (k d).property
  exact closure_minimal hh f.range.isClosed_topologicalClosure (hi x)

end ScottishTwenty.Image
end
