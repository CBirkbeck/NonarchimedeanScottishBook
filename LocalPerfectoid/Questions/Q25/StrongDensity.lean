module

public import LocalPerfectoid.Questions.Q25.StrongWindow
public import LocalPerfectoid.Questions.Q25.StageRings
public import LocalPerfectoid.Questions.Q25.FiniteDynamics

/-! # The affinoid colimit formulation of Problem 25 -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

section Comparison

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X}

/-- Density of the canonical map of rings in the tilde-limit definition
of Scholze and Weinstein, Definition 2.4.1, on an affinoid open cover. -/
def ScholzeWeinsteinCover (T : PathCone F Y) : Prop :=
  ∀ y : Y, ∃ a : AffineOpen Y, y ∈ a.U ∧ DenseRange (stageRingMap T a)

theorem sw_iff_colimit (T : PathCone F Y) :
    ScholzeWeinsteinCover T ↔ ColimitTildeCover T := by
  have h (a : AffineOpen Y) : DenseRange (stageColimitMap T a.j) ↔
      Dense (T.colimitImage a.j : Set (SpaceSections a.A)) := by
    rw [← stageColimitMap_range]
    rfl
  simp only [ScholzeWeinsteinCover, ColimitTildeCover, stageRingMap_dense_iff, h]

variable (p : ℕ) [Fact p.Prime] (T : PathCone F Y)
    (hX : isSheafy X) (hf : TowerCover F) (hY : IsPerfectoidSpace p Y)

include hX hf hY

theorem affinoidTilde_iff : AffinoidTildeCover T ↔ TildeCover T := by
  refine ⟨AffinoidTildeCover.tilde, fun ht y ↦ ?_⟩
  obtain ⟨a, hy, -, -, hd⟩ := affinoid_density_basis p T hX ht hY hf y ⊤ trivial
  exact ⟨a, hy, hd⟩

theorem sw_tilde_iff : ScholzeWeinsteinCover T ↔ TildeCover T :=
  (sw_iff_colimit T).trans ⟨ColimitTildeCover.tilde,
    fun ht ↦ ((affinoidTilde_iff p T hX hf hY).mpr ht).colimit⟩

end Comparison

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (hx : Z.IsLocallyNoetherianAnalytic)
    (hf : AdicSpace.IsFinite f) (p : ℕ) [Fact p.Prime]

include hx hf in
theorem perfect_sw_iff :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) := by
  constructor
  · rintro ⟨Y, T, ht, hY⟩
    exact ⟨Y, T, ((sw_iff_colimit T).mp ht).tilde, hY⟩
  · rintro ⟨Y, T, ht, hY⟩
    exact ⟨Y, T, (sw_tilde_iff p T Z.property.isSheafy (finite_towerCover f hx hf) hY).mpr ht, hY⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] (S : Pair K) (Q : PairOfDefinition K)
    (hQ : Q.ringOfDefinition ≤ S.plus) (g : Z.obj ⟶ aff S Q hQ)

include hx hf g

/-- Problem 25 with the actual colimit over affinoid factorizations. -/
theorem problem25_strong :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔ WindowTest f.hom p :=
  (perfect_sw_iff f hx hf p).trans (problem25 f hx hf p S Q hQ g)

theorem problem25_strong_compact [CompactSpace Z.obj] :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔ FiniteWindowCover f.hom p :=
  (perfect_sw_iff f hx hf p).trans (problem25_compact f hx hf p S Q hQ g)

theorem problem25_strong_universal :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y ∧
      ∀ (W : PreAdicSpace.{0}), IsPerfectoidSpace p W → ∀ L : ℕ → (W ⟶ Z.obj),
        (∀ n, L (n + 1) ≫ f.hom = L n) → ∃! k : W ⟶ Y, ∀ n, k ≫ T.level n = L n) ↔
      WindowTest f.hom p := by
  refine Iff.trans ?_ (problem25_universal f hx hf p S Q hQ g)
  constructor
  · rintro ⟨Y, T, ht, hY, hu⟩
    exact ⟨Y, T, ((sw_iff_colimit T).mp ht).tilde, hY, hu⟩
  · rintro ⟨Y, T, ht, hY, hu⟩
    exact ⟨Y, T, (sw_tilde_iff p T Z.property.isSheafy (finite_towerCover f hx hf) hY).mpr ht, hY,
      hu⟩

theorem problem25_strong_model {Y : PreAdicSpace.{0}} (T : PathCone f.hom Y)
    (hY : isSheafy Y) (ht : ScholzeWeinsteinCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔ WindowTest f.hom p :=
  problem25_model f hx hf p S Q hQ g T hY ((sw_iff_colimit T).mp ht).tilde hu

end ScottishTwentyFive.Eventual.Rigid
end
