module
public import LocalPerfectoid.Questions.Q25.UniformOpens

/-! # Comparing local lifts on a basis of uniform opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X}

/-- A prescribed path assignment gives the range inclusions used to lift sections. -/
theorem level_subset (T : PathCone F Y) {D : PreAdicSpace.{0}} (w : D ⟶ Y)
    (L : ℕ → (Z ⟶ X)) (v : Z → Y) (hv : ∀ z n, (T.level n).base (v z) = (L n).base z)
    (hr : ∀ z, v z ∈ Set.range w.base) (n : ℕ) :
    Set.range (L n).base ⊆ Set.range (w ≫ T.level n).base := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := hr z
  exact ⟨x, (congrArg (T.level n).base hx).trans (hv z n)⟩

variable (T : PathCone F Y)

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)

/-- Refine both spaces independently. Uniformity of the smaller charts and density
on the target basis suffice to promote shared pullbacks to equality over each stage. -/
theorem UniformBasis.levels (hX : isSheafy X) (ha : HasAffineCharts X) (ht : UniformBasis T)
    (hZ : isSheafy Z) (ho : UniformOpens Z)
    (w : aff R W hW ⟶ Y) [IsOpenImmersion w] (hd : Dense (T.images w))
    (L : ℕ → (Z ⟶ X)) (hc : ∀ n, L (n + 1) ≫ F = L n)
    (v : Z → Y) (hv : Continuous v) (he : ∀ z n, (T.level n).base (v z) = (L n).base z)
    (hr : ∀ z, v z ∈ Set.range w.base)
    (f : Z ⟶ aff R W hW) (hf : SharesSections f (fun n ↦ w ≫ T.level n) L)
    (n : ℕ) : f ≫ w ≫ T.level n = L n := by
  apply hom_ext_of_forall_exists_isOpenImmersion hZ
  intro z
  obtain ⟨A, _, _, _, _, _, _, _, P, hP, G, hG, b, hb, hb'⟩ := ha ((T.level n).base (v z))
  let U : Opens X := ⟨Set.range b.base, b.isOpenEmbedding.isOpen_range⟩
  let V : Opens Y := ⟨Set.range w.base, w.isOpenEmbedding.isOpen_range⟩
  obtain ⟨D, _, _, _, _, _, _, _, hD, S, hS, Q, hQ, u, hu, hy, hU, hd'⟩ :=
    ht (v z) (V ⊓ (Opens.map (T.level n).base).obj U) ⟨hr z, hb'⟩
  have hu' : Set.range u.base ⊆ Set.range w.base := fun _ h ↦ (hU h).1
  let j := IsOpenImmersion.lift w u hu'
  have hj : j ≫ w = u := IsOpenImmersion.lift_fac _ _ _
  let O : Opens Z := ⟨v ⁻¹' Set.range u.base, u.isOpenEmbedding.isOpen_range.preimage hv⟩
  obtain ⟨E, _, _, _, _, _, _, _, hE, N, hN, I, hI, k, hk, hx, hO⟩ := ho z O hy
  have hs := level_subset T u (fun n ↦ k ≫ L n) (v ∘ k.base)
    (fun x m ↦ he (k.base x) m) (fun x ↦ hO (Set.mem_range_self x))
  have hl' (m) : (u ≫ T.level (m + 1)) ≫ F = u ≫ T.level m := by rw [Category.assoc, T.compat]
  have hm' (m) : (k ≫ L (m + 1)) ≫ F = k ≫ L m := by rw [Category.assoc, hc]
  obtain ⟨a, h⟩ := weak_lift S Q hQ N hN I hI hX F (fun m ↦ u ≫ T.level m)
    (fun m ↦ k ≫ L m) hl' hm' hd' hs
  have h' : SharesSections a (fun m ↦ j ≫ w ≫ T.level m) (fun m ↦ k ≫ L m) := by
    simp_rw [← Category.assoc, hj]
    exact h
  have hsheaf := sheafy_aff N hN I hI
  have eq := SharesSections.compatible R W hW hsheaf hf hd (level_subset T w L v he hr) j k h'
  have hub : Set.range (u ≫ T.level n).base ⊆ Set.range b.base := by
    rintro _ ⟨t, rfl⟩
    exact (hU (Set.mem_range_self t)).2
  have eq' : a ≫ u ≫ T.level n = k ≫ L n := SharesSections.stage P G hG hsheaf b
    (L := fun m ↦ u ≫ T.level m) (M := fun m ↦ k ≫ L m) h n hub (hs n)
  refine ⟨_, k, hk, hx, ?_⟩
  rw [← Category.assoc, eq, Category.assoc, ← Category.assoc j, hj, eq']

end ScottishTwentyFive.Eventual.Rigid
end
