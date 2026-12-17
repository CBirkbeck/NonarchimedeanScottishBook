module
public import LocalPerfectoid.Questions.Q25.UniformUniversal
public import LocalPerfectoid.Questions.Q25.PathsExist

/-! # Detection on a prescribed sheafy model -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)

theorem StableCover.unique (V : PathCone F Z) (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (hZ : isSheafy Z) (ht : StableCover T) (hv : StableCover V) :
    ∃! e : Y ≅ Z, ∀ n, e.hom ≫ V.level n = T.level n :=
  UniformBasis.unique T V hX ha hY hZ (StableCover.basis T hX ht) (StableCover.basis V hX hv)

variable (p : ℕ) [Fact p.Prime]

/-- A perfectoid tilde-limit identifies every sheafy model having a dense uniform
affinoid basis. In particular all such models are perfectoid. -/
theorem UniformBasis.compare (V : PathCone F Z) (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : UniformBasis T) (hv : TildeCover V) (hZ : IsPerfectoidSpace p Z) :
    IsPerfectoidSpace p Y ∧ ∃! e : Y ≅ Z, ∀ n, e.hom ≫ V.level n = T.level n := by
  have h := UniformBasis.unique T V hX ha hY hZ.2.1.isSheafy ht
    (UniformBasis.of_perfect V p hX hZ hv)
  refine ⟨?_, h⟩
  obtain ⟨e, he, _⟩ := h
  refine PerfectCover.space T p hY ?_
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, ⟨x, hx⟩, hd⟩ :=
    PerfectBasis.cover V p (perfect_basis V p hX hZ hv) (e.hom.base y)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hp, S, hS, Q, hQ, w ≫ e.inv, inferInstance, ⟨x, ?_⟩, ?_⟩
  · exact (congrArg e.inv.base hx).trans (congrArg (fun f ↦ f.base y) e.hom_inv_id)
  · have h' (n : ℕ) : (w ≫ e.inv) ≫ T.level n = w ≫ V.level n := by
      rw [← he n, Category.assoc, e.inv_hom_id_assoc]
    unfold PathCone.images
    simp_rw [h']
    exact hd

theorem UniformBasis.perfect_iff_exists (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : UniformBasis T) :
    IsPerfectoidSpace p Y ↔
      ∃ (Z : PreAdicSpace.{0}) (V : PathCone F Z), TildeCover V ∧ IsPerfectoidSpace p Z := by
  refine ⟨fun h ↦ ⟨Y, T, UniformBasis.tilde T ht, h⟩, ?_⟩
  rintro ⟨Z, V, hv, hZ⟩
  exact (UniformBasis.compare T p V hX ha hY ht hv hZ).1

theorem UniformBasis.perfect_iff_local (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : UniformBasis T) :
    IsPerfectoidSpace p Y ↔ LocalPaths F p :=
  (UniformBasis.perfect_iff_exists T p hX ha hY ht).trans (perfect_tilde_iff p hX ha)

theorem StableCover.perfect_iff_exists (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : StableCover T) :
    IsPerfectoidSpace p Y ↔
      ∃ (Z : PreAdicSpace.{0}) (V : PathCone F Z), TildeCover V ∧ IsPerfectoidSpace p Z :=
  UniformBasis.perfect_iff_exists T p hX ha hY (StableCover.basis T hX ht)

theorem StableCover.perfect_iff_local (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : StableCover T) :
    IsPerfectoidSpace p Y ↔ LocalPaths F p :=
  UniformBasis.perfect_iff_local T p hX ha hY (StableCover.basis T hX ht)

end ScottishTwentyFive.Eventual.Rigid
end
