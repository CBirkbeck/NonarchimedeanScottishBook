module
public import LocalPerfectoid.Questions.Q25.PathsCompact

/-! # Compactness from a cover by opens with affinoid inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

variable {X : PreAdicSpace.{0}} {F : X ⟶ X}

/-- Only a cover by opens with affinoid preimages under all iterates
is required. -/
def TowerCover (F : X ⟶ X) : Prop :=
  ∀ x : X, ∃ V : Opens X, x ∈ V ∧ AffinePreimages F V

theorem TowerCover.finite [CompactSpace X] (h : TowerCover F) :
    ∃ s : Finset (Opens X), (∀ V ∈ s, AffinePreimages F V) ∧ ∀ x : X, ∃ V ∈ s, x ∈ V := by
  classical
  choose V hx hv using h
  have hu : Set.univ ⊆ ⋃ x : X, (V x : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun x ↦ (V x).isOpen) hu
  refine ⟨s.image V, ?_, ?_⟩
  · intro U hU
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
    exact hv x
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨V y, Finset.mem_image_of_mem V hy, hxy⟩

theorem TowerCover.compact [CompactSpace X] (h : TowerCover F) : CompactSpace (Paths F.base) := by
  obtain ⟨s, hs, hx⟩ := h.finite
  let C (V : s) := {x : Paths F.base | x.val 0 ∈ V.val}
  have hc (V) : IsCompact (C V) := compact_affine_cylinder F V.val (hs V.val V.property)
  have he : (⋃ V, C V) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨V, hV, hx'⟩ := hx (x.val 0)
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hx'⟩
  exact ⟨he ▸ isCompact_iUnion hc⟩

theorem TowerCover.affine (h : TowerCover F) : HasAffineCharts X := by
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, j, hj, he⟩ := hV 0
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S, hS, Q, hQ, j, hj, by rw [he]; exact hx⟩

theorem towerCover_of_pullback (hX : HasAffineCharts X) (hf : AffinePullback F) : TowerCover F := by
  intro x
  obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, j, hj, hx⟩ := hX x
  let a : AffineOpen X := { B := B, S := S, hS := hS, Q := Q, hQ := hQ, j := j, hj := hj }
  exact ⟨a.U, hx, hf.preimages a⟩

end ScottishTwentyFive.Eventual.Rigid
end
