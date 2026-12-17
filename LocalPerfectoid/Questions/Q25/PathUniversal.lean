module
public import LocalPerfectoid.Questions.Q25.PathMap
public import LocalPerfectoid.Questions.Q25.PathsExist

/-! # The universal property for perfectoid tilde-limits -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (p : ℕ) [Fact p.Prime]

/-- A perfectoid tilde-limit of an analytic adic dynamical system represents
the functor of compatible maps on all perfectoid test spaces. -/
theorem perfect_tilde_universal (T : PathCone F Y) (hX : isSheafy X)
    (ha : HasAffineCharts X) (ht : TildeCover T)
    (hY : IsPerfectoidSpace p Y) (hZ : IsPerfectoidSpace p Z)
    (L : ℕ → (Z ⟶ X)) (hc : ∀ n, L (n + 1) ≫ F = L n) :
    ∃! f : Z ⟶ Y, ∀ n, f ≫ T.level n = L n := by
  refine TildeCover.glue T ht hZ.2.1.isSheafy L ?_
  intro z
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, ⟨b, hb⟩⟩ := perfect_chart_at p hZ z
  let M (n : ℕ) := w ≫ L n
  have hm (n : ℕ) : M (n + 1) ≫ F = M n := by unfold M; rw [Category.assoc, hc]
  let v : aff S Q hQ → Paths F.base := fun x ↦
    ⟨fun n ↦ (M n).base x, fun n ↦ congrArg (fun f ↦ f.base x) (hm n)⟩
  have hv : Continuous v := (continuous_pi fun n ↦ (M n).base.hom.continuous).subtype_mk _
  obtain ⟨y, hy⟩ := T.points.surjective (v b)
  obtain ⟨C, _, _, _, _, _, _, _, hpC, R, hR, W, hW, u, hu, ⟨x, hx⟩, hd⟩ :=
    PerfectBasis.cover T p (perfect_basis T p hX hY ht) y
  let N (n : ℕ) := u ≫ T.level n
  have hn (n : ℕ) : N (n + 1) ≫ F = N n := by unfold N; rw [Category.assoc, T.compat]
  obtain ⟨U, hb', g, hg⟩ := overlap_general p R hR W hW S hS Q hQ hX F N M hn hm ha hd
    (T.points ∘ u.base) v (T.points.isOpenEmbedding.comp u.isOpenEmbedding) hv
    (fun x n ↦ T.at_level (u.base x) n) (fun _ _ ↦ rfl) b ⟨x, (congrArg T.points hx).trans hy⟩
  let i := (aff S Q hQ).ofRestrict U.isOpenEmbedding
  refine ⟨_, i ≫ w, inferInstance, ⟨⟨b, hb'⟩, hb⟩, g ≫ u, fun n ↦ ?_⟩
  rw [Category.assoc, Category.assoc]
  exact hg n

/-- Uniqueness up to unique isomorphism over all stages. -/
theorem perfect_tilde_unique (T : PathCone F Y) (V : PathCone F Z) (hX : isSheafy X)
    (ha : HasAffineCharts X) (ht : TildeCover T) (hv : TildeCover V)
    (hY : IsPerfectoidSpace p Y) (hZ : IsPerfectoidSpace p Z) :
    ∃! e : Y ≅ Z, ∀ n, e.hom ≫ V.level n = T.level n := by
  obtain ⟨f, hf, hu⟩ := perfect_tilde_universal p V hX ha hv hZ hY T.level T.compat
  obtain ⟨g, hg, _⟩ := perfect_tilde_universal p T hX ha ht hY hZ V.level V.compat
  have hfg : f ≫ g = 𝟙 Y := by
    apply TildeCover.unique T ht hY.2.1.isSheafy
    intro n
    rw [Category.assoc, hg, hf, Category.id_comp]
  have hgf : g ≫ f = 𝟙 Z := by
    apply TildeCover.unique V hv hZ.2.1.isSheafy
    intro n
    rw [Category.assoc, hf, hg, Category.id_comp]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e he ↦ Iso.ext (hu e.hom he)⟩

end ScottishTwentyFive.Eventual.Rigid
end
