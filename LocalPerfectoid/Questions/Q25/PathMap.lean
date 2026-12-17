module
public import LocalPerfectoid.Questions.Q25.ConeUnique
public import LocalPerfectoid.Questions.Q25.AnalyticCharts

/-! # Maps to a tilde-limit from local compatible maps -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory CategoryTheory.Limits PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X}

theorem TildeCover.glue (T : PathCone F Y) (ht : TildeCover T)
    (hZ : isSheafy Z) (L : ℕ → (Z ⟶ X))
    (h : ∀ z : Z, ∃ (D : PreAdicSpace.{0}) (i : D ⟶ Z), IsOpenImmersion i ∧
      z ∈ Set.range i.base ∧ ∃ g : D ⟶ Y, ∀ n, g ≫ T.level n = i ≫ L n) :
    ∃! f : Z ⟶ Y, ∀ n, f ≫ T.level n = L n := by
  have loc (z : Z) : ∃ U : Opens Z, z ∈ U ∧ ∃ g : Z.restrict U.isOpenEmbedding ⟶ Y,
      ∀ n, g ≫ T.level n = Z.ofRestrict U.isOpenEmbedding ≫ L n := by
    obtain ⟨D, i, hi, hz, g, hg⟩ := h z
    let U : Opens Z := ⟨Set.range i.base, i.isOpenEmbedding.isOpen_range⟩
    let e := IsOpenImmersion.isoRestrictOfRangeEq i (O := U) rfl
    have he : e.inv ≫ i = Z.ofRestrict U.isOpenEmbedding :=
      IsOpenImmersion.isoRestrictOfRangeEq_inv_comp i (O := U) rfl
    exact ⟨U, hz, e.inv ≫ g, fun n ↦ by rw [Category.assoc, hg, ← Category.assoc, he]⟩
  choose U hz g hg using loc
  have hU : ⨆ z, U z = ⊤ := top_unique (fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hz z⟩)
  let k (z : Z) := Z.ofRestrict (U z).isOpenEmbedding
  have hcomp (x y : Z) : pullback.fst (k x) (k y) ≫ g x = pullback.snd (k x) (k y) ≫ g y := by
    refine TildeCover.unique T ht
      (isSheafy_of_isOpenImmersion hZ (pullback.fst (k x) (k y) ≫ k x)) ?_
    intro n
    rw [Category.assoc, Category.assoc, hg, hg]
    exact pullback.condition_assoc _
  let f := glueMorphisms hZ U hU g hcomp
  have hf (n : ℕ) : f ≫ T.level n = L n := by
    apply hom_ext_of_ofRestrict hZ U hU
    intro x
    unfold f
    rw [ofRestrict_glueMorphisms_assoc, hg]
  exact ⟨f, hf, fun _ he ↦ TildeCover.unique T ht hZ (fun n ↦ (he n).trans (hf n).symm)⟩

/-- Every perfectoid point admits an open immersion from an actual
complete perfectoid affinoid. -/
theorem perfect_chart_at (p : ℕ) (hZ : IsPerfectoidSpace p Z) (z : Z) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsPerfectoidTateRing p B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Z), IsOpenImmersion w ∧ z ∈ Set.range w.base := by
  obtain ⟨U, hU, hz⟩ := hZ.2.2 z
  obtain ⟨C, _, _, _, _, _, _, _, hp, R, hR, W, hW, ⟨e⟩⟩ := (mem_propOpens_iff _).mp hU
  let w := e.inv ≫ Z.ofRestrict U.isOpenEmbedding
  let y : Z.restrict U.isOpenEmbedding := ⟨z, hz⟩
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hp, R, hR, W, hW, w, inferInstance, e.hom.base y,
    congrArg (fun a ↦ (Z.ofRestrict U.isOpenEmbedding).base (a.base y)) e.hom_inv_id⟩

end ScottishTwentyFive.Eventual.Rigid
end
