module

public import LocalPerfectoid.Questions.Q20.ContentEtale

/-! # A criterion for étaleness by scalar functionals -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TensorProduct

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]

/-- Reducedness at one fibre suffices for scalar descent along the
radical of the entire extended prime. -/
theorem scalar_of_reduced (q : Ideal S) [q.IsPrime] [IsReduced (q.Fiber T)]
    (l : T →ₗ[S] S) (v : T) (hv : v ∈ (q.map (algebraMap S T)).radical) : l v ∈ q := by
  let f : T →ₐ[S] q.Fiber T := Algebra.TensorProduct.includeRight
  have hq : q.map (algebraMap S T) ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change f (algebraMap S T a) = 0
    rw [AlgHom.commutes,
      IsScalarTower.algebraMap_apply S q.ResidueField, Ideal.algebraMap_residueField_eq_zero.mpr ha,
      map_zero]
  have hz : f v = 0 := by
    apply IsReduced.eq_zero
    obtain ⟨n, hn⟩ := hv
    exact ⟨n, by rw [← map_pow]; exact hq hn⟩
  let L := (Algebra.linearMap S q.ResidueField).comp l
  change (1 : q.ResidueField) ⊗ₜ[S] v = 0 at hz
  have he := congrArg (L.liftBaseChange q.ResidueField) hz
  rw [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at he
  exact Ideal.algebraMap_residueField_eq_zero.mp he

/-- Every étale algebra satisfies principal radical descent, without
assumptions on the residue fields or on finiteness as a module. -/
theorem full_of_etale [Algebra.Etale S T] : Full S T := by
  intro q _ l d hd v hv
  have : IsReduced (q.Fiber T) :=
    Algebra.FormallyUnramified.isReduced_of_field q.ResidueField _
  apply scalar_of_reduced q l v
  exact Ideal.radical_mono
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hd))) hv

/-- For finite projective algebras over a base with perfect residue fields
it suffices to test scalar descent on principal ideals. -/
theorem full_iff_etale [Module.Finite S T] [Module.Projective S T]
    (hf : ∀ (q : Ideal S) [q.IsPrime], PerfectField q.ResidueField) :
    Full S T ↔ Algebra.Etale S T :=
  ⟨fun h ↦ h.etale hf, fun _ ↦ full_of_etale⟩

end ScottishTwenty.Content
end
