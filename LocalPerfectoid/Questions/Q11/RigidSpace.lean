module

public import LocalPerfectoid.Questions.Q11.RigidAff

/-! # Rigid spaces with admissible affinoid atlases

A morphism is an open immersion if its pullback along every map from
an affinoid is the inclusion of an admissible open, using the classical
strong G-topology. Rigid spaces form the full subcategory of sheaves
admitting a covering by open affinoid subspaces.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B D : Aff K} {F G : Aff K ⥤ Type}

theorem map_id (x : F.obj A) : F.map (𝟙 A) x = x := by rw [F.map_id]; rfl

theorem map_comp (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by rw [F.map_comp]; rfl

theorem natural (τ : F ⟶ G) (f : A ⟶ B) (x : F.obj A) :
    τ.app B (F.map f x) = G.map f (τ.app A x) :=
  ConcreteCategory.congr_hom (τ.naturality f) x

def yon (x : F.obj A) : points A ⟶ F where
  app B := TypeCat.ofHom fun f ↦ F.map f x
  naturality B D g := by
    ext f
    exact (map_comp (F := F) (A := A) (B := B) f g x).symm

theorem yon_id (A : Aff K) : yon (F := points A) (𝟙 A) = 𝟙 _ := rfl

theorem yon_ext {τ σ : points A ⟶ F} (h : τ.app A (𝟙 A) = σ.app A (𝟙 A)) :
    τ = σ := by
  ext B f
  exact (natural τ (A := A) (B := B) f (𝟙 A)).trans ((congrArg (F.map f) h).trans
    (natural σ (A := A) (B := B) f (𝟙 A)).symm)

def OpenImmersion (j : F ⟶ G) : Prop :=
  (∀ A, Function.Injective (j.app A)) ∧
  ∀ (A : Aff K) (y : G.obj A), ∃ V : StrongAdmissibleOpen K A,
    ∀ (B : Aff K) (φ : A →ₐ[K] B), G.map (X := A) (Y := B) φ y ∈ Set.range (j.app B) ↔
      Set.range (B.aff.maximalSpectrumComap φ) ⊆ (V : Set _)

theorem open_id (F : Aff K ⥤ Type) : OpenImmersion (𝟙 F) := by
  refine ⟨fun _ ↦ Function.injective_id, fun A y ↦ ⟨⊤, fun B φ ↦ ?_⟩⟩
  rw [StrongAdmissibleOpen.coe_top]
  exact iff_of_true ⟨_, rfl⟩ (Set.subset_univ _)

variable {I : Type} {U : I → Aff K} (x : ∀ i, F.obj (U i))

def Covers : Prop :=
  ∀ (A : Aff K) (a : F.obj A), ∃ (J : Type) (_ : Finite J) (W : J → AffinoidSubdomain K A),
    (∀ y, ∃ j, y ∈ W j) ∧ ∀ j, ∃ (i : I) (f : U i ⟶ piece (W j)),
      F.map f (x i) = F.map (toPiece (W j)) a

def IsSpace (F : Aff K ⥤ Type) : Prop :=
  AffinoidSheaf F ∧ ∃ (I : Type) (U : I → Aff K) (x : ∀ i, F.obj (U i)),
    (∀ i, OpenImmersion (yon (x i))) ∧ Covers x

theorem points_isSpace (A : Aff K) : IsSpace (points A) := by
  refine ⟨points_isSheaf A, Unit, fun _ ↦ A, fun _ ↦ 𝟙 A, fun _ ↦ open_id _, ?_⟩
  intro B a
  refine ⟨Unit, inferInstance, fun _ ↦ ⊤, fun y ↦ ⟨(), ?_⟩, fun j ↦ ⟨(), ?_, ?_⟩⟩
  · rw [← SetLike.mem_coe, coe_top]
    exact Set.mem_univ _
  · exact (⊤ : AffinoidSubdomain K B).toSections.comp a
  · rfl

/-- The full category of rigid spaces over a complete nonarchimedean field. -/
structure Space (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] where
  presheaf : Aff K ⥤ Type
  space : IsSpace presheaf

instance : Category.{1} (Space K) where
  Hom X Y := X.presheaf ⟶ Y.presheaf
  id X := 𝟙 X.presheaf
  comp f g := f ≫ g
  id_comp f := Category.id_comp (show _ ⟶ _ from f)
  comp_id f := Category.comp_id (show _ ⟶ _ from f)
  assoc f g h := Category.assoc (show _ ⟶ _ from f) g h

def Sp (A : Aff K) : Space K := ⟨_, points_isSpace A⟩

def Space.IsOpenImmersion {X Y : Space K} (f : X ⟶ Y) : Prop :=
  OpenImmersion (F := X.presheaf) (G := Y.presheaf) f

theorem AffinoidSheaf.ext (hF : AffinoidSheaf F) {J : Type} [Finite J]
    (W : J → AffinoidSubdomain K A)
    (hc : ∀ x, ∃ j, x ∈ W j) {x y : F.obj A}
    (h : ∀ j, F.map (toPiece (W j)) x = F.map (toPiece (W j)) y) : x = y := by
  refine (hF A W hc (fun j ↦ F.map (toPiece (W j)) y) ?_).unique h (fun _ ↦ rfl)
  intro i j Z hi hj
  have e (j) (h : Z ≤ W j) : toPiece (W j) ≫ res h = toPiece Z := restrict_comp_toSections _
  rw [map_comp, map_comp, e, e]

end ScottishEleven.Rigid
end
