module
public import LocalPerfectoid.Questions.Q25.AmbientSections

/-! # Local approximation of all return cones from ambient finite levels -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable {F : X ⟶ X} (T : PathCone F Y)

/-- A basis of complete uniform affinoid charts on the proposed adic limit.
The tilde-limit density condition uses actual sections on opens of X,
without any references to return maps or choices of rings on X. -/
def UniformBasis : Prop :=
  ∀ y : Y, ∀ O : Opens Y, y ∈ O →
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsUniform B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧
      Set.range w.base ⊆ (O : Set Y) ∧ Dense (T.images w)

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [IsTateRing A] (P : PairOfDefinition A)
    (hs : IsSheafyForEveryPresentation (powerBoundedSubring A))
    (f : A →+* A) (hc : Continuous f)
    (L : PathCone (dynamics P hs f hc) Z) (w : aff S Q hQ ⟶ Z)

theorem dense_chart (hd : Dense (L.images w)) :
    let v := onChart P hs f hc L S Q hQ w
    DenseLocal S hS Q hQ (fun _ ↦ P) (fun i ↦ (v i).toRingHom)
      (fun i ↦ (v i).continuous_toRingHom) (fun i ↦ (v i).map_mem_plus) := by
  let I := presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
  intro _ b
  have he : I.hom.val (I.inv.val b) = b := congrArg (fun g ↦ g.val b) I.inv_hom_id
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage I.hom.property) (hd _)
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  apply subset_closure
  exact ⟨i, chart_image S hS Q hQ P (w ≫ L.level i) (I.hom.val x)
    (by rw [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply]; exact hi)⟩

theorem approx_chart (hd : Dense (L.images w)) :
    let v := onChart P hs f hc L S Q hQ w
    LocallyApproximable S hS Q hQ (fun _ ↦ P) (fun i ↦ (v i).toRingHom)
      (fun i ↦ (v i).continuous_toRingHom) (fun i ↦ (v i).map_mem_plus) := by
  intro _ y b
  refine ⟨⊤, Opens.mem_top y, ?_⟩
  have h := dense_chart S hS Q hQ P hs f hc L w hd
  apply closure_minimal _ (isClosed_closure.preimage (coeff_cont S Q ⊤)) (h b)
  exact fun _ h' ↦ subset_closure h'

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (r : ReturnChart F K)

theorem UniformBasis.approx (h : UniformBasis T) : r.approx T := by
  let O := T.above r.j
  let k := Y.ofRestrict O.isOpenEmbedding
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, ⟨x, hx⟩, hO, hd⟩ :=
    h (k.base y) O y.property
  have hwk : Set.range w.base ⊆ Set.range k.base := by
    intro z hz
    exact ⟨⟨z, hO hz⟩, rfl⟩
  let l := IsOpenImmersion.lift k w hwk
  have hl : l ≫ k = w := IsOpenImmersion.lift_fac _ _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hS, Q, hQ, l, inferInstance, ⟨x, ?_⟩, ?_⟩
  · exact k.isOpenEmbedding.injective ((congrArg (fun g ↦ g.base x) hl).trans hx)
  · apply approx_chart S hS Q hQ _ _ _ _ (r.cone T) l
    exact (show Dense (T.images (l ≫ k)) from hl.symm ▸ hd).mono (image_return T r l)

variable {I : Type*} (R : I → ReturnChart F K) (p : ℕ) [Fact p.Prime]
    [IsPerfectoidField p K]

theorem tilde_iff (hY : isSheafy Y) (h : UniformBasis T)
    (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base) :
    IsPerfectoidSpace p Y ↔ ∀ i, (R i).test p :=
  periodic_perfectoid_iff p T R hY hR (fun i ↦ UniformBasis.approx T (R i) h)

end ScottishTwentyFive.Eventual.Rigid
end
