module

public import LocalPerfectoid.Questions.Q11.RigidAcross
public import LocalPerfectoid.Questions.Q11.RigidDiagram

/-! # The scalar extension functor

We work on the full category of rigid spaces equipped with a chosen
representing object for scalar extension. Morphisms here are *all* rigid
morphisms of the original spaces, with no chartwise condition.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

structure Extended (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] where
  source : Space K
  target : Space L
  unit : Relative source.presheaf target.presheaf
  universal : ExtendsScalars (X := source) (Y := target) unit

namespace Extended

instance : Category.{1} (Extended K L) where
  Hom X Y := X.source.presheaf ⟶ Y.source.presheaf
  id X := 𝟙 X.source.presheaf
  comp f g := f ≫ g
  id_comp f := Category.id_comp (show _ ⟶ _ from f)
  comp_id f := Category.comp_id (show _ ⟶ _ from f)
  assoc f g h := Category.assoc (show _ ⟶ _ from f) g h

def forget : Extended K L ⥤ Space K where
  obj X := X.source
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : Extended K L}

abbrev hom (f : X ⟶ Y) : X.source.presheaf ⟶ Y.source.presheaf := f

def extend (f : X ⟶ Y) : X.target.presheaf ⟶ Y.target.presheaf :=
  (X.universal Y.target (Relative.before (hom f) Y.unit)).choose

theorem extend_commutes (f : X ⟶ Y) : X.unit.after (extend f) = Relative.before (hom f) Y.unit :=
  (X.universal Y.target (Relative.before (hom f) Y.unit)).choose_spec.1

theorem extend_unique (f : X ⟶ Y) (g : X.target.presheaf ⟶ Y.target.presheaf)
    (h : X.unit.after g = Relative.before (hom f) Y.unit) : extend f = g :=
  ((X.universal Y.target (Relative.before (hom f) Y.unit)).choose_spec.2 g h).symm

theorem extend_app (f : X ⟶ Y) {A : Aff K} {B : Aff L} (u : Across A B)
    (x : X.source.presheaf.obj A) :
    (extend f).app B (X.unit.app u x) = Y.unit.app u ((hom f).app A x) :=
  congrArg (fun η ↦ η.app u x) (extend_commutes f)

theorem extend_id (X : Extended K L) : extend (𝟙 X) = 𝟙 _ := extend_unique _ _ rfl

theorem extend_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    extend (f ≫ g) = extend f ≫ extend g := by
  refine extend_unique _ _ (Relative.ext fun {A B} u x ↦ ?_)
  change (extend g).app B ((extend f).app B (X.unit.app u x)) =
    Z.unit.app u ((hom g).app A ((hom f).app A x))
  rw [extend_app, extend_app]

def scalarExtension : Extended K L ⥤ Space L where
  obj X := X.target
  map f := extend f
  map_id X := extend_id X
  map_comp f g := extend_comp f g

/-- Choice of a different representative of the same extension changes the
result by the canonical isomorphism induced by the identity. -/
def compare (X Y : Extended K L) (h : X.source = Y.source) :
    X.target ≅ Y.target := by
  let e : X ⟶ Y := show X.source ⟶ Y.source from eqToHom h
  let i : Y ⟶ X := show Y.source ⟶ X.source from eqToHom h.symm
  have hi : e ≫ i = 𝟙 X := show eqToHom h ≫ eqToHom h.symm = 𝟙 X.source by simp
  have he : i ≫ e = 𝟙 Y := show eqToHom h.symm ≫ eqToHom h = 𝟙 Y.source by simp
  exact scalarExtension.mapIso ⟨e, i, hi, he⟩

end Extended
end ScottishEleven.Rigid
end

/-! # Scalar extension from affine charts

Local factorization of semilinear affinoid tests determines relative
morphisms. The universal property on each chart, compatibility on the
actual overlaps and effective gluing give the global universal property.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {X : Space K} {Y Z : Space L} {I : Type}

namespace Atlas

variable (D : Atlas X I) (D' : Atlas Y I)

variable (L) in
/-- Affinoid tests over the larger field are locally obtained from
an original chart, after refinement of the test over the smaller field. -/
def TestCover : Prop :=
  ∀ (A : Aff K) (B : Aff L) (α : Across A B) (x : X.presheaf.obj A),
    ∃ (J : Type) (_ : Finite J) (W : J → AffinoidSubdomain L B),
      (∀ z, ∃ j, z ∈ W j) ∧ ∀ j, ∃ (E : Aff K) (i : I) (f : A ⟶ E) (g : D.U i ⟶ E)
        (β : Across E (piece (W j))),
        α.post (E := piece (W j)) (toPiece (W j)) = β.pre (D := A) f ∧
          X.presheaf.map f x = X.presheaf.map g (D.x i)

theorem relative_ext (hD : D.TestCover L) {G : Aff L ⥤ Type} (hG : AffinoidSheaf G)
    (φ ψ : Relative X.presheaf G)
    (e : ∀ i (B : Aff L) (α : Across (D.U i) B), φ.app α (D.x i) = ψ.app α (D.x i)) :
    φ = ψ := by
  refine Relative.ext fun {A B} α x ↦ ?_
  obtain ⟨J, hJ, W, hW, h⟩ := hD A B α x
  refine hG.ext W hW (fun j ↦ ?_)
  obtain ⟨E, i, f, g, β, he, hx⟩ := h j
  exact (φ.post α (E := piece (W j)) (toPiece (W j)) x).symm.trans
    ((congrArg (fun a ↦ φ.app a x) he).trans
    ((φ.pre β (D := A) f x).trans ((congrArg (φ.app β) hx).trans
    ((φ.pre β (D := D.U i) g (D.x i)).symm.trans ((e i _ _).trans
    ((ψ.pre β (D := D.U i) g (D.x i)).trans ((congrArg (ψ.app β) hx.symm).trans
    ((ψ.pre β (D := A) f x).symm.trans ((congrArg (fun a ↦ ψ.app a x) he.symm).trans
      (ψ.post α (E := piece (W j)) (toPiece (W j)) x))))))))))

theorem universal (hD : D.TestCover L) (η : Relative X.presheaf Y.presheaf)
    (e : ∀ i, Across (D.U i) (D'.U i)) (h : ∀ i, (e i).Represents)
    (hu : ∀ i, η.app (e i) (D.x i) = D'.x i)
    (ho : ∀ i j, ∃ δ : Across (D.O i j) (D'.O i j),
      (e i).post (E := D'.O i j) (D'.l i j) = δ.pre (D := D.U i) (D.l i j) ∧
      (e j).post (E := D'.O i j) (D'.r i j) = δ.pre (D := D.U j) (D.r i j)) :
    ExtendsScalars (X := X) (Y := Y) η := by
  intro Z φ
  let y (i) := φ.app (e i) (D.x i)
  have hy (i j) : Z.presheaf.map (D'.left i j) (y i) =
      Z.presheaf.map (D'.right i j) (y j) := by
    obtain ⟨δ, hl, hr⟩ := ho i j
    exact (φ.post (e i) (E := D'.O i j) (D'.l i j) _).symm.trans
      ((congrArg (fun a ↦ φ.app a (D.x i)) hl).trans
      ((φ.pre δ (D := D.U i) (D.l i j) _).trans ((congrArg (φ.app δ) (D.agree i j)).trans
      ((φ.pre δ (D := D.U j) (D.r i j) _).symm.trans
      ((congrArg (fun a ↦ φ.app a (D.x j)) hr.symm).trans
      (φ.post (e j) (E := D'.O i j) (D'.r i j) _))))))
  obtain ⟨τ, hτ, huniq⟩ := D'.glue Z.space.1 y hy
  refine ⟨τ, D.relative_ext hD Z.space.1 _ _ ?_, fun σ hσ ↦ huniq σ ?_⟩
  · intro i B α
    obtain ⟨g, rfl, _⟩ := h i B α
    have eq : (η.after τ).app (e i) (D.x i) = φ.app (e i) (D.x i) := by
      change τ.app _ (η.app _ _) = y i
      rw [hu, hτ]
    exact ((η.after τ).post (e i) (E := B) g _).trans
      ((congrArg (Z.presheaf.map (X := D'.U i) (Y := B) g) eq).trans
        (φ.post (e i) (E := B) g _).symm)
  · intro i
    rw [← hu]
    exact congrArg (fun ρ ↦ ρ.app (e i) (D.x i)) hσ

end Atlas
end ScottishEleven.Rigid
end
