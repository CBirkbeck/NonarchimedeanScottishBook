module
public import LocalPerfectoid.Questions.Q25.UniformLevels

/-! # Universal maps to a tilde-limit on a uniform affinoid basis -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)

/-- A uniform dense basis on the target is enough for the universal property
against sheafy test spaces admitting any basis of uniform affinoids. -/
theorem UniformBasis.universal (hX : isSheafy X) (ha : HasAffineCharts X)
    (ht : UniformBasis T) (hZ : isSheafy Z) (ho : UniformOpens Z)
    (L : ℕ → (Z ⟶ X)) (hc : ∀ n, L (n + 1) ≫ F = L n) :
    ∃! f : Z ⟶ Y, ∀ n, f ≫ T.level n = L n := by
  let m : Z → Paths F.base := fun z ↦
    ⟨fun n ↦ (L n).base z, fun n ↦ congrArg (fun f ↦ f.base z) (hc n)⟩
  have hm : Continuous m := (continuous_pi fun n ↦ (L n).base.hom.continuous).subtype_mk _
  let v := T.points.symm ∘ m
  have hv : Continuous v := T.points.symm.continuous.comp hm
  have he (z : Z) (n : ℕ) : (T.level n).base (v z) = (L n).base z := by
    rw [← T.at_level]
    unfold v
    rw [Function.comp_apply, T.points.apply_symm_apply]
  refine TildeCover.glue T (UniformBasis.tilde T ht) hZ L ?_
  intro z
  obtain ⟨C, _, _, _, _, _, _, _, hu, R, hR, W, hW, w, hw, hy, _, hd⟩ := ht (v z) ⊤ trivial
  let O : Opens Z := ⟨v ⁻¹' Set.range w.base, w.isOpenEmbedding.isOpen_range.preimage hv⟩
  obtain ⟨B, _, _, _, _, _, _, _, hb, S, hS, Q, hQ, i, hi, hz, hO⟩ := ho z O hy
  let N (n : ℕ) := w ≫ T.level n
  let M (n : ℕ) := i ≫ L n
  have hn (n : ℕ) : N (n + 1) ≫ F = N n := by unfold N; rw [Category.assoc, T.compat]
  have hc' (n : ℕ) : M (n + 1) ≫ F = M n := by unfold M; rw [Category.assoc, hc]
  have he' (x : aff S Q hQ) (n : ℕ) : (T.level n).base ((v ∘ i.base) x) = (M n).base x :=
    he (i.base x) n
  have hr (x : aff S Q hQ) : (v ∘ i.base) x ∈ Set.range w.base := hO (Set.mem_range_self x)
  obtain ⟨a, h⟩ := weak_lift R W hW S hS Q hQ hX F N M hn hc' hd
    (level_subset T w M (v ∘ i.base) he' hr)
  refine ⟨_, i, hi, hz, a ≫ w, fun n ↦ ?_⟩
  rw [Category.assoc]
  exact UniformBasis.levels T R W hW hX ha ht (sheafy_aff S hS Q hQ) (ho.of_open i) w hd M hc'
    (v ∘ i.base) (hv.comp i.isOpenEmbedding.continuous) he' hr a h n

/-- Two sheafy tilde-limits with dense uniform affinoid bases agree over the tower. -/
theorem UniformBasis.unique (V : PathCone F Z) (hX : isSheafy X) (ha : HasAffineCharts X)
    (hY : isSheafy Y) (hZ : isSheafy Z) (ht : UniformBasis T) (hv : UniformBasis V) :
    ∃! e : Y ≅ Z, ∀ n, e.hom ≫ V.level n = T.level n := by
  obtain ⟨f, hf, hu⟩ := UniformBasis.universal V hX ha hv hY
    (UniformBasis.opens T ht) T.level T.compat
  obtain ⟨g, hg, _⟩ := UniformBasis.universal T hX ha ht hZ
    (UniformBasis.opens V hv) V.level V.compat
  have hfg : f ≫ g = 𝟙 Y := by
    apply TildeCover.unique T (UniformBasis.tilde T ht) hY
    intro n
    rw [Category.assoc, hg, hf, Category.id_comp]
  have hgf : g ≫ f = 𝟙 Z := by
    apply TildeCover.unique V (UniformBasis.tilde V hv) hZ
    intro n
    rw [Category.assoc, hf, hg, Category.id_comp]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e he ↦ Iso.ext (hu e.hom he)⟩

end ScottishTwentyFive.Eventual.Rigid
end
