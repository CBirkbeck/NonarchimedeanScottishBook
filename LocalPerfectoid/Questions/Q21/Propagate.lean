module
public import LocalPerfectoid.Questions.Q21.DivisorMove
public import LocalPerfectoid.Questions.Q21.DivisorComplete
public import LocalPerfectoid.Questions.Q21.DivisorDense

/-! # Strict multiplication survives both completed Laurent charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber Topology Filter
open ScottishNine.Laurent TauCeti.Huber.PairOfDefinition
attribute [local instance] Classical.decEq

variable {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]

theorem loc_inducing (z : D) (hi : IsInducing (fun x : D ↦ z * x))
    (hd : ∀ x : Mod z, Clopen.Split x)
    (P : PairOfDefinition D) (T : Finset D) (s f : D)
    (h : P.HasDenominatorPower T s (Localization.Away s))
    (hT : (s = 1 ∧ T = {f, 1}) ∨ (f = 1 ∧ T = {1})) :
    letI := P.locUniformSpace T s (Localization.Away s) h
    IsInducing (fun x : Localization.Away s ↦ algebraMap D _ z * x) := by
  let S := Localization.Away s
  let := P.locUniformSpace T s S h
  have := P.isUniformAddGroup_locUniformSpace T s S h
  have := P.isTopologicalRing_locUniformSpace T s S h
  let l := AddMonoidHom.mulLeft (algebraMap D S z)
  change IsInducing l
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  have hc : Continuous l := by
    change Continuous (fun x : S ↦ algebraMap D S z * x)
    exact Continuous.mul (f := fun _ : S ↦ algebraMap D S z) (g := fun x : S ↦ x)
      continuous_const continuous_id
  refine le_antisymm (map_le_iff_le_comap.mp (show Tendsto l (𝓝 0) (𝓝 0) from
    by simpa only [map_zero] using hc.tendsto 0)) ?_
  have hb := hasBasis_nhds_zero_locTopology P T s S h
  rw [← locUniformSpace_toTopologicalSpace] at hb
  apply hb.ge_iff.mpr
  intro n _
  have hs : s = 1 ∨ f = 1 := hT.imp And.left And.left
  obtain ⟨V, hV, hv⟩ := small_lift z s f hs hi hd _ (P.hasBasis_nhds_zero.mem_of_mem
    (show True from trivial) (i := n))
  obtain ⟨m, _, hm⟩ := P.hasBasis_nhds_zero.mem_iff.mp hV
  refine mem_comap.mpr ⟨_, hb.mem_of_mem (i := m) trivial, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := exists_laurent_poly P T s f hT m (x := l x) hx
  obtain ⟨q, hq, hx⟩ := hv x p (fun i ↦ hm (hp i)) he
  rw [← hx]
  exact laurent_poly_mem P T s f hT n hq

/-- The clopen dichotomy is sufficient at every stage. -/
theorem propagates {A : Type} [CommRing A] [TopologicalSpace A] (z : A) : Propagates z := by
  intro D _ _ _ _ _ _ _ _ σ hd _ hs P T s h hT
  apply strict_of_inducing z σ hd hs P T s h hT
  let S := Localization.Away s
  let := P.locUniformSpace T s S h
  have := P.isUniformAddGroup_locUniformSpace T s S h
  have := P.isTopologicalRing_locUniformSpace T s S h
  obtain ⟨f, hf⟩ : ∃ f : D, (s = 1 ∧ T = {f, 1}) ∨ (f = 1 ∧ T = {1}) := by
    rcases hT with ⟨hs, f, ht⟩ | ⟨_, _, ht⟩
    · exact ⟨f, Or.inl ⟨hs, ht⟩⟩
    exact ⟨1, Or.inr ⟨rfl, ht⟩⟩
  simp only [toCompletionLoc_apply]
  exact complete_inducing _ (loc_inducing (σ z) hd.1 (fun x ↦ (hs x).1) P T s f h hf)

end ScottishTwentyOne.TameRoot
end
