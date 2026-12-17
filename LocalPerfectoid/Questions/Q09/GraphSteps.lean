module

public import LocalPerfectoid.Questions.Q09.Eliminate
public import LocalPerfectoid.Questions.Q09.AnalyticStep

/-! # Passage from successive graph relations to simultaneous graph relations -/

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti TauCeti.Huber Topology Filter Laurent Branch
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] {n : ℕ}
    {R : Type} [CommRing R]

omit [CompleteSpace A] [IsUniformAddGroup A] in
private theorem empty_graph [IsUniform A] (g : A) (f : Fin 0 → A) :
    GraphGood g f ∧ Syzygy (equations g f) := by
  let I := Ideal.span (Set.range (equations g f))
  have hI : I = ⊥ := by simp [I]
  have hi : Function.Injective (Ideal.Quotient.mk I) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI)
  let e := RingEquiv.ofBijective (Ideal.Quotient.mk I) ⟨hi, Ideal.Quotient.mk_surjective⟩
  have ho := QuotientRing.isOpenQuotientMap_mk I
  have hc : Continuous e.symm := ho.isQuotientMap.continuous_iff.mpr
    (show Continuous (e.symm ∘ e) by
      rw [show (e.symm ∘ e) = id from funext e.symm_apply_apply]; exact continuous_id)
  let T : Fin 0 → Set A := fun _ ↦ {1}
  have : IsUniform (Series 0 A) :=
    (isUniform_iff_of_ringEquiv (weightedRestrictedSubringFinZeroEquiv T)
      (continuous_weightedRestrictedSubringFinZeroEquiv T)
      (continuous_weightedRestrictedSubringFinZeroEquiv_symm T)).mpr inferInstance
  refine ⟨⟨?_, IsUniform.of_ringEquiv e ho.continuous hc⟩, ?_⟩
  · change IsClosed (I : Set (Series 0 A))
    rw [hI]
    exact isClosed_singleton
  intro c _
  exact ⟨0, fun i ↦ Fin.elim0 i⟩

theorem insert_equation (φ : R →+* A) (g : R) (f : Fin (n + 1) → R)
    (i : Fin (n + 1))
    (h : IsClosedEmbedding (fun x ↦ equation φ g (f i) * x))
    (tail : let ψ := nextMap φ g (f i)
            GraphGood (ψ g) (ψ ∘ f ∘ i.succAbove) ∧
            Syzygy (equations (ψ g) (ψ ∘ f ∘ i.succAbove))) :
    GraphGood (φ g) (φ ∘ f) ∧ Syzygy (equations (φ g) (φ ∘ f)) := by
  obtain ⟨hi, u, ho, hk, ht⟩ := eliminate φ g f i h
  obtain ⟨⟨hc, hu⟩, hs⟩ := tail
  let : DecidableEq (Fin (n + 1)) := fun _ _ ↦ Classical.propDecidable _
  exact ⟨quotient_step_reindex i u ho hk (finSuccAboveEquiv i) ht hc hu,
    Syzygy.step i u ho.surjective hk hi (hs.reindex (finSuccAboveEquiv i) ht)⟩

private theorem of_list [IsUniform A] (φ : R →+* A) (g : R) (f : Fin n → R)
    (h : Steps g (List.ofFn f) φ) :
    GraphGood (φ g) (φ ∘ f) ∧ Syzygy (equations (φ g) (φ ∘ f)) := by
  induction n generalizing A with
  | zero => exact empty_graph _ _
  | succ n ih =>
    rw [List.ofFn_succ, Steps] at h
    obtain ⟨hi, hu, ht⟩ := h
    let _ : UniformSpace (Mod (equation φ g (f 0))) := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup (Mod (equation φ g (f 0))) := isUniformAddGroup_of_addCommGroup
    obtain ⟨_, _⟩ := complete_mod hi
    apply insert_equation φ g f 0 hi
    rw [Fin.succAbove_zero]
    exact ih _ _ ht

/-- With any chosen first relation, the one-variable strict embeddings
give a closed graph ideal, a uniform quotient and first Koszul exactness. -/
theorem simultaneous (φ : R →+* A) (g : R) (f : Fin (n + 1) → R)
    (i : Fin (n + 1)) (h : Steps g (f i :: List.ofFn (f ∘ i.succAbove)) φ) :
    GraphGood (φ g) (φ ∘ f) ∧ Syzygy (equations (φ g) (φ ∘ f)) := by
  rw [Steps] at h
  obtain ⟨hi, hu, ht⟩ := h
  let _ : UniformSpace (Mod (equation φ g (f i))) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Mod (equation φ g (f i))) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := complete_mod hi
  exact insert_equation φ g f i hi (of_list _ _ _ ht)

end ScottishNine.Analytic
end
