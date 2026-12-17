module
public import LocalPerfectoid.Questions.Q25.AtlasComparison
public import LocalPerfectoid.Questions.Q25.LocalCriterion
public import LocalPerfectoid.Questions.Q26.Challenge

/-! # An arbitrary locally dense perfectoid limit of a finite affinoid self-map is affinoid -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function
open Topology TopologicalSpace UniformSpace CategoryTheory
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local
open PreAdicSpace ScottishBook.Question26

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    (f : A →+* A) (X : PreAdicSpace.{0}) (e : X ≃ₜ Isometric.compatible f)
    (a : ℕ → A →+* SpaceSections X) (p : ℕ) [Fact p.Prime]

/-- The prescribed adic model has a cover by perfectoid affinoid opens with
dense pullbacks from arbitrary finite-stage opens containing their images. -/
def PerfectAtlas : Prop :=
  ∀ x : X, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsPerfectoidTateRing p B) (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : presentationLimitPreAdicSpace Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ X)
    (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus),
      IsOpenImmersion w ∧ x ∈ Set.range w.base ∧ (∀ n z, v (n + 1) (f z) = v n z) ∧
      (∀ y i, ((e (w.base y)).val i).val = ValuationSpectrum.comap (v i) y.val) ∧
      (∀ i z, w.appTop (a i z) = (presentationLimitPreAdicSpaceTopIso Q S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).inv.val (v i z)) ∧
      DenseLocal S hs Q hQ P v hc hp

omit [Fact p.Prime] in
theorem PerfectAtlas.uniform (h : PerfectAtlas f X e a p) : UniformAtlas f X e a := by
  intro x
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hs, Q, hQ, w, P, v, hc, hp, hw, hx, hv, he, ha, hd⟩ := h x
  have := IsPerfectoidTateRing.isUniform p (R := B)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hs, Q, hQ, w, P, v, hc, hp, hw, hx, hv, he, ha,
    ?_⟩
  intro y b
  refine ⟨⊤, Opens.mem_top y, ?_⟩
  apply closure_minimal _ (isClosed_closure.preimage (coeff_cont S Q ⊤)) (hd b)
  exact fun _ h' ↦ subset_closure h'

theorem PerfectAtlas.locallyDense (h : PerfectAtlas f X e a p) : LocallyDense f p := by
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hs, Q, hQ, w, P, v, hc, hp, hw, ⟨y, rfl⟩, hv, he, ha, hd⟩ :=
    h x
  exact ⟨B, _, _, _, _, _, _, _, S, hs, Q, hQ, P, v, hc, hp, y, inferInstance, hv, he y, hd⟩

theorem uniform_affinoid (hX : isSheafy X) (hl : UniformAtlas f X e a)
    (H : AffinoidLimit f p) :
    IsPerfectoidAffinoid p X ∧ Dense (⋃ i, Set.range (a i)) := by
  obtain ⟨C, _, _, _, _, _, _, _, R, u, hC, hr, huc, hup, hu, hd, E, hE⟩ := H
  have := LocalPerfectoid.ScottishBook.Step.stable p C
  obtain ⟨W, hW⟩ := exists_pairOfDefinition_ringOfDefinition_le R.isRingOfIntegralElements.isOpen
  obtain ⟨φ, hφ, hφ'⟩ := comparison_of_atlas f X e a R W hW hr u huc hup hu hd E hE hX hl
  refine ⟨⟨C, _, _, _, _, _, _, _, hC, R, hr, W, hW, ⟨φ⟩⟩, ?_⟩
  let ψ := presentationLimitAppTop W R.plus R.isRingOfIntegralElements.isPowerBounded_of_mem hW
    φ.hom
  have hψ : Surjective ψ := by
    intro b
    let I := presentationLimitPreAdicSpaceTopIso W R.plus
      R.isRingOfIntegralElements.isPowerBounded_of_mem hW
    refine ⟨I.hom.val (φ.inv.appTop b), ?_⟩
    unfold ψ I
    rw [presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply,
      presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply, ← RingHom.comp_apply,
      ← PreAdicSpace.Hom.appTop_comp, φ.hom_inv_id, PreAdicSpace.Hom.appTop_id, RingHom.id_apply]
  intro y
  obtain ⟨c, rfl⟩ := hψ y
  have hc : Continuous ψ := continuous_presentationLimitAppTop _ _ _ _ _
  apply closure_minimal _ (isClosed_closure.preimage hc) (hd c)
  intro z hz
  obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.mp hz
  exact subset_closure (Set.mem_iUnion.mpr ⟨i, b, (hφ' i b).symm⟩)

/-- Once a dense perfectoid model exists, one chart of the specified
model realizes the required local density. -/
theorem perfectAtlas_of_affinoid [CompleteSpace A] (hX : isSheafy X) (hl : UniformAtlas f X e a)
    (H : AffinoidLimit f p) : PerfectAtlas f X e a p := by
  obtain ⟨C, _, _, _, _, _, _, _, R, u, hC, hr, huc, hup, hu, hd, E, hE⟩ := H
  have := LocalPerfectoid.ScottishBook.Step.stable p C
  obtain ⟨W, hW⟩ := exists_pairOfDefinition_ringOfDefinition_le R.isRingOfIntegralElements.isOpen
  obtain ⟨φ, hφ, hφ'⟩ := comparison_of_atlas f X e a R W hW hr u huc hup hu hd E hE hX hl
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  intro x
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hC, R, hr, W, hW, φ.inv, fun _ ↦ P, u, huc, hup,
    inferInstance, ⟨φ.hom.base x, ?_⟩, hu, ?_, ?_, ?_⟩
  · exact congrArg (fun g ↦ g.base x) φ.hom_inv_id
  · intro y i
    have h : e (φ.inv.base y) = E y := (hφ _).symm.trans (congrArg E
      (congrArg (fun g ↦ g.base y) φ.inv_hom_id))
    rw [h]
    exact hE y i
  · intro i z
    rw [← hφ', ← RingHom.comp_apply, ← presentationLimitAppTop_comp, φ.inv_hom_id,
      presentationLimitAppTop_id]
  · apply hd.mono
    intro b hb
    obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.mp hb
    have h : ⊤ ≤ (Opens.map (spaComapTopHom (u i) (huc i) (hup i))).obj ⊤ :=
      fun _ _ ↦ trivial
    exact ⟨i, ⊤, h, scalar P ⊤ z, pull_scalar R hr W hW P (u i) (huc i) (hup i) h z⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K A] [CompleteSpace A] [Nontrivial A] [IsPerfectoidField p K]
    (hA : IsAffinoidAlgebra K A) (σ : A →ₐ[K] A) (hf : σ.Finite)

include hA hf in
/-- No global affinoid presentation of the limit is assumed. -/
theorem perfect_atlas_affinoid (hX : isSheafy X)
    (E : X ≃ₜ Isometric.compatible σ.toRingHom) (h : PerfectAtlas σ.toRingHom X E a p) :
    Condition hA σ p ∧ IsPerfectoidAffinoid p X ∧ Dense (⋃ i, Set.range (a i)) := by
  have H := (local_iff_global hA σ hf p).mp (PerfectAtlas.locallyDense _ _ _ _ _ h)
  exact ⟨(Stable.affinoid_iff p hA σ hf).mp H,
    uniform_affinoid _ _ _ _ _ hX (PerfectAtlas.uniform _ _ _ _ _ h) H⟩

include hA hf in
theorem atlas_iff (hX : isSheafy X) (E : X ≃ₜ Isometric.compatible σ.toRingHom) :
    PerfectAtlas σ.toRingHom X E a p ↔ UniformAtlas σ.toRingHom X E a ∧ Condition hA σ p := by
  refine ⟨fun h ↦ ⟨PerfectAtlas.uniform _ _ _ _ _ h,
    (local_iff hA σ hf p).mp (PerfectAtlas.locallyDense _ _ _ _ _ h)⟩, fun h ↦ ?_⟩
  exact perfectAtlas_of_affinoid _ _ _ _ _ hX h.1 ((Stable.affinoid_iff p hA σ hf).mpr h.2)

end ScottishTwentyFive.Eventual.Model
end
