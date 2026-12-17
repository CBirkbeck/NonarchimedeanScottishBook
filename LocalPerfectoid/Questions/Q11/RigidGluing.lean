module

public import LocalPerfectoid.Questions.Q11.RigidSpace

/-! # Effective gluing against any rigid space

A family of maps out of the charts which agrees on common affinoid tests
glues uniquely to a map out of the space. The target can be any sheaf.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {F G : Aff K ⥤ Type} {I : Type} {U : I → Aff K} {x : ∀ i, F.obj (U i)}

def Compatible (x : ∀ i, F.obj (U i)) (y : ∀ i, G.obj (U i)) : Prop :=
  ∀ (D : Aff K) (i j : I) (f : U i ⟶ D) (g : U j ⟶ D),
    F.map f (x i) = F.map g (x j) → G.map f (y i) = G.map g (y j)

def Extends (x : ∀ i, F.obj (U i)) (y : ∀ i, G.obj (U i))
    {A : Aff K} (a : F.obj A) (b : G.obj A) : Prop :=
  ∀ (D : Aff K) (k : A ⟶ D) (i : I) (f : U i ⟶ D),
    F.map k a = F.map f (x i) → G.map k b = G.map f (y i)

theorem on_restriction {A : Aff K} {V W : AffinoidSubdomain K A} (h : V ≤ W)
    (a : F.obj A) : F.map (res h) (F.map (toPiece W) a) = F.map (toPiece V) a := by
  rw [map_comp, show toPiece W ≫ res h = toPiece V from restrict_comp_toSections h]

abbrev pull {A D : Aff K} (W : AffinoidSubdomain K A) (k : A ⟶ D) :
    piece W ⟶ piece (A := D) (W.comap k) := W.comapSections k

theorem on_preimage {A D : Aff K} (W : AffinoidSubdomain K A) (k : A ⟶ D)
    (a : F.obj A) :
    F.map (toPiece (W.comap (B := D) k)) (F.map k a) =
      F.map (pull W k)
        (F.map (toPiece W) a) := by
  rw [map_comp, map_comp]
  have h : k ≫ toPiece (A := D) (W.comap k) =
      toPiece W ≫ pull W k :=
    AlgHom.ext fun z ↦ (W.comapSections_toSections k z).symm
  rw [h]

theorem Covers.section (hc : Covers x) (hG : AffinoidSheaf G)
    {y : ∀ i, G.obj (U i)} (hy : Compatible x y) (A : Aff K) (a : F.obj A) :
    ∃! b : G.obj A, Extends x y a b := by
  obtain ⟨J, hJ, W, hW, hs⟩ := hc A a
  choose i f hf using hs
  have he (j l : J) (Z : AffinoidSubdomain K A) (hj : Z ≤ W j) (hl : Z ≤ W l) :
      G.map (res hj) (G.map (f j) (y (i j))) = G.map (res hl) (G.map (f l) (y (i l))) := by
    rw [map_comp, map_comp]
    apply hy
    rw [← map_comp, ← map_comp, hf, hf, on_restriction, on_restriction]
  obtain ⟨b, hb, hu⟩ := hG A W hW _ he
  refine ⟨b, ?_, ?_⟩
  · intro D k l g hg
    refine hG.ext (fun j ↦ (W j).comap (B := D) k) (fun d ↦ by
      obtain ⟨j, hj⟩ := hW (D.aff.maximalSpectrumComap k d)
      exact ⟨j, (mem_comap _ _ _).mpr hj⟩) ?_
    intro j
    rw [on_preimage, hb, map_comp, map_comp]
    apply hy
    rw [← map_comp, ← map_comp, hf, ← on_preimage, hg]
  · exact fun b' hb' ↦ hu b' (fun j ↦ hb' _ _ _ _ (hf j).symm)

theorem Covers.hom_ext (hc : Covers x) (hG : AffinoidSheaf G) {τ σ : F ⟶ G}
    (he : ∀ i, τ.app (U i) (x i) = σ.app (U i) (x i)) : τ = σ := by
  ext A a
  change τ.app A a = σ.app A a
  obtain ⟨J, hJ, W, hW, hs⟩ := hc A a
  refine hG.ext W hW (fun j ↦ ?_)
  obtain ⟨i, f, hf⟩ := hs j
  rw [← natural, ← natural, ← hf, natural, natural, he]

/-- Gluing along an arbitrary affinoid atlas, not just a separated one. -/
theorem Covers.glue (hc : Covers x) (hG : AffinoidSheaf G)
    {y : ∀ i, G.obj (U i)} (hy : Compatible x y) :
    ∃! τ : F ⟶ G, ∀ i, τ.app (U i) (x i) = y i := by
  choose b hb hu using fun A a ↦ (show ∃ b : G.obj A,
    Extends x y a b ∧ ∀ b', Extends x y a b' → b' = b from hc.section hG hy A a)
  let τ : F ⟶ G := {
    app A := TypeCat.ofHom (b A)
    naturality A D k := by
      ext a
      change b D (F.map k a) = G.map k (b A a)
      exact (hu _ _ (G.map k (b A a)) (fun E g i f h ↦ by
        rw [map_comp] at h ⊢
        exact hb _ _ _ _ _ _ h)).symm }
  have e (i : I) : τ.app (U i) (x i) = y i := by
    have h := hb (U i) (x i) (U i) (𝟙 _) i (𝟙 _) rfl
    rw [map_id, map_id] at h
    exact h
  exact ⟨τ, e, fun σ hσ ↦ hc.hom_ext hG (fun i ↦ (hσ i).trans (e i).symm)⟩

end ScottishEleven.Rigid
end
