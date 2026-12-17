module

public import LocalPerfectoid.Questions.Q18.FiniteSite
public import LocalPerfectoid.Questions.Q18.FrameSheaf
public import Mathlib.CategoryTheory.HomCongr

/-! # Stages of the tower represent frames -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry
open Matrix Opposite FibreSite
open scoped FintypeCatDiscrete

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

def actionMaps (n : ℕ) (U : Covers S) :
    ((classification S x).functor.obj U ⟶ Frames.action ρ hc n) ≃ Matrices ρ n U where
  toFun a := ⟨a.hom.hom, fun g u ↦ by
    have h := a.hom.comm g
    rw [classification_action] at h
    exact ConcreteCategory.congr_hom h u⟩
  invFun w := ObjectProperty.homMk (Action.Hom.mk (FintypeCat.homMk w.val) (fun g ↦ by
    rw [classification_action]
    apply FintypeCat.hom_ext
    exact w.property g))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps to the constructed stage expressed as equivariant families of
invertible matrices on the fibre. -/
def maps (n : ℕ) (U : Covers S) :
    (U ⟶ stage S x ρ hc n) ≃ Matrices ρ n U :=
  ((classification S x).fullyFaithfulFunctor.homEquiv).trans
    ((Iso.homCongr (Iso.refl _) (frame S x ρ hc n)).trans (actionMaps S x ρ hc n U))

theorem maps_apply (n : ℕ) (U : Covers S) (a : U ⟶ stage S x ρ hc n)
    (u : (geometricFibre S x).obj U) :
    (maps S x ρ hc n U a).val u =
      ((classification S x).functor.map a ≫ (frame S x ρ hc n).hom).hom.hom u := by
  change ((𝟙 _ ≫ (classification S x).functor.map a ≫ (frame S x ρ hc n).hom).hom.hom u) = _
  rw [Category.id_comp]

theorem maps_post (i j : ℕ) (h : i ≤ j) (U : Covers S) (a : U ⟶ stage S x ρ hc j)
    (u : (geometricFibre S x).obj U) :
    (maps S x ρ hc i U (a ≫ project S x ρ hc i j h)).val u =
      Frames.project p d i j h ((maps S x ρ hc j U a).val u) := by
  rw [maps_apply, Functor.map_comp, Category.assoc, frame_natural, ← Category.assoc, maps_apply]
  rfl

theorem classification_map {U V : Covers S} (f : V ⟶ U) :
    ((classification S x).functor.map f).hom.hom = (geometricFibre S x).map f := by
  change ((Frames.equiv x).functor.map ((equivalence S).inverse.map f)).hom.hom = _
  rfl

theorem maps_as (n : ℕ) (U : Covers S) (a : U ⟶ stage S x ρ hc n) :
    maps S x ρ hc n U a = actionMaps S x ρ hc n U
      ((classification S x).functor.map a ≫ (frame S x ρ hc n).hom) := by
  change actionMaps S x ρ hc n U (𝟙 _ ≫ _ ≫ _) = _
  rw [Category.id_comp]
  rfl

theorem actionMaps_pre (n : ℕ) {U V : Covers S} (f : V ⟶ U)
    (a : (classification S x).functor.obj U ⟶ Frames.action ρ hc n)
    (v : (geometricFibre S x).obj V) :
    (actionMaps S x ρ hc n V ((classification S x).functor.map f ≫ a)).val v =
      (actionMaps S x ρ hc n U a).val ((geometricFibre S x).map f v) := by
  exact congrArg (fun m : (geometricFibre S x).obj V ⟶ (geometricFibre S x).obj U ↦ a.hom.hom (m v))
    (classification_map S x f)

theorem maps_pre (n : ℕ) {U V : Covers S} (f : V ⟶ U) (a : U ⟶ stage S x ρ hc n)
    (v : (geometricFibre S x).obj V) :
    (maps S x ρ hc n V (f ≫ a)).val v =
      (maps S x ρ hc n U a).val ((geometricFibre S x).map f v) := by
  rw [maps_as, maps_as, Functor.map_comp, Category.assoc]
  exact actionMaps_pre S x ρ hc n f _ v

variable (L : Sheaf (finiteSite S x) AddCommGrpCat.{0}) {n : ℕ}
    (e : Frames.Vectors p d n ≃+ Fibre (geometricFibre S x) L)
    (he : ∀ g v, transport (geometricFibre S x) L.obj g (e v) =
      e (Frames.act (Frames.reduce p d n (ρ g)) v))

/-- The stage represents the functor of frames of the sheaf. -/
def represent (U : Covers S) : (U ⟶ stage S x ρ hc n) ≃
    Frame (geometricFibre S x) L p d n U :=
  (maps S x ρ hc n U).trans (frameEquiv (lifts S x) e he U)

theorem germ_represent (U : Covers S) (a : U ⟶ stage S x ρ hc n)
    (u : (geometricFibre S x).obj U) (j : Fin d) :
    germ (geometricFibre S x) L.obj U u ((represent S x ρ hc L e he U a).val j) =
      e (Frames.act ((maps S x ρ hc n U a).val u) (Pi.single j 1)) :=
  germ_frameEquiv (lifts S x) e he _ _ _

theorem represent_pre {U V : Covers S} (f : V ⟶ U) (a : U ⟶ stage S x ρ hc n) :
    represent S x ρ hc L e he V (f ≫ a) =
      restrictFrame f (represent S x ρ hc L e he U a) :=
  restrict_frameEquiv (lifts S x) e he f (maps S x ρ hc n U a)
    (maps S x ρ hc n V (f ≫ a)) (maps_pre S x ρ hc n f a)

theorem represent_post (K : Sheaf (finiteSite S x) AddCommGrpCat.{0})
    (f : K ⟶ L) (b : Frames.Vectors p d (n + 1) ≃+ Fibre (geometricFibre S x) K)
    (hb : ∀ g v, transport (geometricFibre S x) K.obj g (b v) =
      b (Frames.act (Frames.reduce p d (n + 1) (ρ g)) v))
    (h : ∀ v, ontoMap (geometricFibre S x) f (b v) = e (Frames.modMap p n ∘ v))
    (U : Covers S) (a : U ⟶ stage S x ρ hc (n + 1)) (j : Fin d) :
    (represent S x ρ hc L e he U (a ≫ project S x ρ hc n (n + 1) (Nat.le_succ _))).val j =
      f.hom.app (op U) ((represent S x ρ hc K b hb U a).val j) :=
  project_frameEquiv (lifts S x) e he f b hb h (maps S x ρ hc (n + 1) U a)
    (maps S x ρ hc n U (a ≫ project S x ρ hc n (n + 1) (Nat.le_succ _)))
    (maps_post S x ρ hc n (n + 1) (Nat.le_succ _) U a) j

end ScottishEighteen.Affinoid
end
