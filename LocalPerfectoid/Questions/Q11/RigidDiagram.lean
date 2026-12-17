module

public import LocalPerfectoid.Questions.Q11.RigidOpen

/-! # Atlases with affinoid intersections, gluing and separatedness -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {I : Type} {X Y : Space K}

/-- An open affinoid covering, with each pairwise pullback represented
by an affinoid. Pullbacks are stated on all affinoid test objects. -/
structure Atlas (X : Space K) (I : Type) where
  U : I → Aff K
  x : ∀ i, X.presheaf.obj (U i)
  open_chart : ∀ i, OpenImmersion (yon (x i))
  cover : Covers x
  O : I → I → Aff K
  l : ∀ i j, U i →ₐ[K] O i j
  r : ∀ i j, U j →ₐ[K] O i j
  square : ∀ i j, X.presheaf.map (X := U i) (Y := O i j) (l i j) (x i) =
    X.presheaf.map (X := U j) (Y := O i j) (r i j) (x j)
  pullback : ∀ i j (B : Aff K) (f : U i →ₐ[K] B) (g : U j →ₐ[K] B),
    X.presheaf.map (X := U i) (Y := B) f (x i) =
      X.presheaf.map (X := U j) (Y := B) g (x j) ↔
    ∃! b : O i j →ₐ[K] B, b.comp (l i j) = f ∧ b.comp (r i j) = g

namespace Atlas

variable (D : Atlas X I)

abbrev left (i j : I) : D.U i ⟶ D.O i j := D.l i j
abbrev right (i j : I) : D.U j ⟶ D.O i j := D.r i j

theorem agree (i j : I) :
    X.presheaf.map (D.left i j) (D.x i) = X.presheaf.map (D.right i j) (D.x j) :=
  D.square i j

theorem compatible_iff {G : Aff K ⥤ Type} {y : ∀ i, G.obj (D.U i)} :
    Compatible D.x y ↔ ∀ i j, G.map (D.left i j) (y i) = G.map (D.right i j) (y j) := by
  refine ⟨fun h i j ↦ h _ _ _ _ _ (D.agree i j), ?_⟩
  intro h B i j f g e
  obtain ⟨b, ⟨hl, hr⟩, _⟩ := (D.pullback i j B f g).mp e
  let k : D.O i j ⟶ B := b
  rw [← show D.left i j ≫ k = f from hl, ← show D.right i j ≫ k = g from hr,
    ← map_comp, ← map_comp, h]

theorem glue {G : Aff K ⥤ Type} (hG : AffinoidSheaf G) (y : ∀ i, G.obj (D.U i))
    (hy : ∀ i j, G.map (D.left i j) (y i) = G.map (D.right i j) (y j)) :
    ∃! τ : X.presheaf ⟶ G, ∀ i, τ.app (D.U i) (D.x i) = y i :=
  D.cover.glue hG (D.compatible_iff.mpr hy)

def chart (i : I) : Sp (D.U i) ⟶ X := yon (D.x i)

theorem coequalizer (y : ∀ i, points (D.U i) ⟶ Y.presheaf)
    (hy : ∀ i j,
      yon (F := points (D.U i)) (A := D.O i j) (D.left i j) ≫ y i =
      yon (F := points (D.U j)) (A := D.O i j) (D.right i j) ≫ y j) :
    ∃! f : X ⟶ Y, ∀ i, D.chart i ≫ f = y i := by
  let z (i) := (y i).app (D.U i) (𝟙 (D.U i))
  have hz (i j) : Y.presheaf.map (D.left i j) (z i) = Y.presheaf.map (D.right i j) (z j) := by
    unfold z
    exact (natural (y i) (D.left i j) (𝟙 (D.U i))).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hy i j) (D.O i j)) (𝟙 (D.O i j))).trans
        (natural (y j) (D.right i j) (𝟙 (D.U j))))
  obtain ⟨τ, hτ, hu⟩ := D.glue Y.space.1 z hz
  refine ⟨τ, fun i ↦ yon_ext ?_, fun σ hσ ↦ hu σ (fun i ↦ ?_)⟩
  · change τ.app _ (X.presheaf.map (𝟙 _) (D.x i)) = z i
    rw [map_id, hτ]
  · have hh := ConcreteCategory.congr_hom
      (NatTrans.congr_app (show yon (D.x i) ≫ (show X.presheaf ⟶ Y.presheaf from σ) = y i
        from hσ i) (D.U i)) (𝟙 (D.U i))
    change (show X.presheaf ⟶ Y.presheaf from σ).app _
      (X.presheaf.map (𝟙 _) (D.x i)) = z i at hh
    rwa [map_id] at hh

/-- Closedness of the diagonal tested on an affinoid covering of the product. -/
def ClosedDiagonal : Prop :=
  ∀ i j, ∃ (P : Aff K) (a : D.U i →ₐ[K] P) (b : D.U j →ₐ[K] P)
    (δ : P →ₐ[K] D.O i j), AffinoidProduct a b ∧ δ.comp a = D.l i j ∧
      δ.comp b = D.r i j ∧ Function.Surjective δ

end Atlas

def Space.Separated (X : Space K) : Prop :=
  ∃ (I : Type) (D : Atlas X I), D.ClosedDiagonal

end ScottishEleven.Rigid
end
