module
public import LocalPerfectoid.Questions.Q25.StableOpens

/-! # A comparison theorem for unrelated covers of a tilde-limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)

/-- The dense chart and the stably uniform chart through a point may be
different. A rational refinement of the first inside the second, followed by
a rational refinement of the second inside the first refinement, suffices. -/
theorem StableOpens.basis (hX : isSheafy X) (ht : TildeCover T) (h : StableOpens Y) :
    UniformBasis T := by
  intro y U hy
  obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, ⟨x, hx⟩, hd⟩ := ht y
  obtain ⟨D, _, _, _, _, _, _, _, hD, R, W, hW, u, hu, hy'⟩ := h y
  let M : Opens Y := ⟨Set.range u.base, u.isOpenEmbedding.isOpen_range⟩
  let A := (Opens.map w.base).obj (M ⊓ U)
  have hA : x ∈ A := show w.base x ∈ M ⊓ U from hx.symm ▸ (show y ∈ M ⊓ U from ⟨hy', hy⟩)
  obtain ⟨E, _, _, _, _, _, _, _, N, hN, I, hI, j, hj, ⟨a, ha⟩, ho, _, hf⟩ :=
    refine_top S hS Q hQ x A hA
  have hs : Set.range (j ≫ w).base ⊆ Set.range u.base := by
    rintro _ ⟨b, rfl⟩
    exact (ho (Set.mem_range_self b)).1
  let i := IsOpenImmersion.lift u (j ≫ w) hs
  have hi : IsOpenImmersion i := IsOpenImmersion.isOpenImmersion_lift _ _ _
  let O : Opens (spa R.plus) := ⟨Set.range i.base, i.isOpenEmbedding.isOpen_range⟩
  obtain ⟨C, _, _, _, _, _, _, _, hC, P, hP, G, hG, r, hr, ⟨b, hb⟩, hr', hf'⟩ :=
    stable_refinement R W hW (i.base a) O (Set.mem_range_self _)
  let l := IsOpenImmersion.lift i r hr'
  have hl : IsOpenImmersion l := IsOpenImmersion.isOpenImmersion_lift _ _ _
  have he : l ≫ i = r := IsOpenImmersion.lift_fac _ _ _
  have hf'' : FractionDense l := FractionDense.cancel l i
    (by rw [he]; exact FractionDense.of_chart R W hW P G hG r hf')
  have hb' : l.base b = a :=
    i.isOpenEmbedding.injective ((congrArg (fun f ↦ f.base b) he).trans hb)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hC, P, hP, G, hG, l ≫ j ≫ w, inferInstance, ⟨b, ?_⟩, ?_, ?_⟩
  · rw [comp_base_apply, comp_base_apply, hb', ha, hx]
  · rintro _ ⟨t, rfl⟩
    exact (ho (Set.mem_range_self (l.base t))).2
  · simpa only [Category.id_comp] using
      nested_dense T P G hG hX w j (𝟙 _) l hd (by rwa [Category.id_comp])
        (by rwa [Category.comp_id])

theorem StableOpens.universal (hX : isSheafy X) (ha : HasAffineCharts X)
    (ht : TildeCover T) (h : StableOpens Y) (hZ : isSheafy Z) (ho : StableOpens Z)
    (L : ℕ → (Z ⟶ X)) (hc : ∀ n, L (n + 1) ≫ F = L n) :
    ∃! f : Z ⟶ Y, ∀ n, f ≫ T.level n = L n :=
  UniformBasis.universal T hX ha (StableOpens.basis T hX ht h) hZ ho.uniform L hc

theorem StableOpens.unique (V : PathCone F Z) (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (hZ : isSheafy Z) (ht : TildeCover T) (hv : TildeCover V)
    (hu : StableOpens Y) (hw : StableOpens Z) :
    ∃! e : Y ≅ Z, ∀ n, e.hom ≫ V.level n = T.level n :=
  UniformBasis.unique T V hX ha hY hZ (StableOpens.basis T hX ht hu) (StableOpens.basis V hX hv hw)

variable (p : ℕ) [Fact p.Prime]

theorem StableOpens.perfect_iff_exists (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : TildeCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔
      ∃ (Z : PreAdicSpace.{0}) (V : PathCone F Z), TildeCover V ∧ IsPerfectoidSpace p Z :=
  UniformBasis.perfect_iff_exists T p hX ha hY (StableOpens.basis T hX ht hu)

theorem StableOpens.perfect_iff_local (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (ht : TildeCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔ LocalPaths F p :=
  UniformBasis.perfect_iff_local T p hX ha hY (StableOpens.basis T hX ht hu)

end ScottishTwentyFive.Eventual.Rigid
end
