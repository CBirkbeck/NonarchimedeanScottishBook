module
public import LocalPerfectoid.Questions.Q25.PathMap
public import LocalPerfectoid.Questions.Q25.SharedSections
public import LocalPerfectoid.Questions.Q25.WeakLift

/-! # Uniform opens on test spaces and uniform tilde-limit bases -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X}

/-- The source of maps to a tilde-limit can have a basis of uniform opens.
No density or chosen tower on the source is required. -/
def UniformOpens (Z : PreAdicSpace.{0}) : Prop :=
  ∀ z : Z, ∀ U : Opens Z, z ∈ U →
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsUniform B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
      (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
      (w : aff S Q hQ ⟶ Z), IsOpenImmersion w ∧ z ∈ Set.range w.base ∧
        Set.range w.base ⊆ (U : Set Z)

theorem UniformOpens.of_open (h : UniformOpens Z) (j : Y ⟶ Z) [IsOpenImmersion j] :
    UniformOpens Y := by
  intro y O hy
  let U : Opens Z := ⟨j.base '' (O : Set Y), j.isOpenEmbedding.isOpenMap _ O.isOpen⟩
  obtain ⟨B, _, _, _, _, _, _, _, hu, S, hS, Q, hQ, w, hw, ⟨x, hx⟩, ho⟩ :=
    h (j.base y) U ⟨y, hy, rfl⟩
  have hr : Set.range w.base ⊆ Set.range j.base := by
    intro z hz
    obtain ⟨a, _, ha⟩ := ho hz
    exact ⟨a, ha⟩
  let k := IsOpenImmersion.lift j w hr
  have hk : k ≫ j = w := IsOpenImmersion.lift_fac _ _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hu, S, hS, Q, hQ, k, IsOpenImmersion.isOpenImmersion_lift _ _ _, ⟨x, ?_⟩, ?_⟩
  · exact j.isOpenEmbedding.injective ((congrArg (fun f ↦ f.base x) hk).trans hx)
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, e⟩ := ho (Set.mem_range_self b)
    have e' : k.base b = a := j.isOpenEmbedding.injective
      ((congrArg (fun f ↦ f.base b) hk).trans e.symm)
    exact e'.symm ▸ ha

variable (T : PathCone F Y)

theorem UniformBasis.opens (h : UniformBasis T) : UniformOpens Y := by
  intro y U hy
  obtain ⟨B, _, _, _, _, _, _, _, hu, S, hS, Q, hQ, w, hw, hx, ho, _⟩ := h y U hy
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hu, S, hS, Q, hQ, w, hw, hx, ho⟩

theorem UniformBasis.tilde (h : UniformBasis T) : TildeCover T := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hx, _, hd⟩ := h y ⊤ trivial
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, S, hS, Q, hQ, w, hw, hx, hd⟩

theorem UniformBasis.of_perfect (p : ℕ) [Fact p.Prime] (hX : isSheafy X)
    (hY : IsPerfectoidSpace p Y) (h : TildeCover T) : UniformBasis T := by
  intro y U hy
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, hx, ho, hd⟩ :=
    perfect_basis T p hX hY h y U hy
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, IsPerfectoidTateRing.isUniform p, S, hS, Q, hQ, w, hw, hx, ho, hd⟩

end ScottishTwentyFive.Eventual.Rigid
end
