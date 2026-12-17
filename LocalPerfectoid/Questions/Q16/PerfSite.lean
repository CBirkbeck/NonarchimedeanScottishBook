module
public import LocalPerfectoid.Questions.Q16.ProOpen
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! # Passing from the affinoid basis to all perfectoid spaces -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open CategoryTheory TauCeti TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable (p : ℕ) [Fact p.Prime]

/-- Perfectoid spaces in characteristic p. Each point has an open
neighbourhood isomorphic to the adic space of a perfectoid pair. -/
structure Space where
  adic : AdicSpace.{0}
  cover : ∀ x : adic.obj, ∃ (X : Aff p) (u : X.space ⟶ adic),
    PreAdicSpace.IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base

namespace Space

instance : Category.{0} (Space p) where
  Hom X Y := X.adic ⟶ Y.adic
  id X := 𝟙 X.adic
  comp f g := f ≫ g
  id_comp f := Category.id_comp (show _ ⟶ _ from f)
  comp_id f := Category.comp_id (show _ ⟶ _ from f)
  assoc f g h := Category.assoc (show _ ⟶ _ from f) g h

def affine : Aff p ⥤ Space p where
  obj X := ⟨X.space, fun x ↦ ⟨X, 𝟙 X.space,
    inferInstanceAs (PreAdicSpace.IsOpenImmersion (𝟙 X.space.obj)), x, rfl⟩⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (affine p).Full where map_surjective f := ⟨f, rfl⟩
instance : (affine p).Faithful where map_injective h := h

variable {p} (J : GrothendieckTopology (Aff p))

/-- Pullbacks of covering sieves to affinoid tests must cover in the
given topology. Below this topology is characterized by generators. -/
def topology : GrothendieckTopology (Space p) where
  sieves T := {S | ∀ (U : Aff p) (g : (affine p).obj U ⟶ T),
    (S.pullback g).functorPullback (affine p) ∈ J U}
  top_mem' _ _ _ := J.top_mem _
  pullback_stable' := by
    intro X Y S f h U g
    rw [← Sieve.pullback_comp]
    exact h U (g ≫ f)
  transitive' := by
    intro X S hs R h U g
    refine J.transitive (hs U g) _ ?_
    intro V f hf
    refine J.superset_covering ?_ (h hf V (𝟙 _))
    intro W k hk
    change R ((affine p).map k ≫ 𝟙 _ ≫ (affine p).map f ≫ g) at hk
    change R ((affine p).map (k ≫ f) ≫ g)
    rwa [Functor.map_comp, Category.assoc, ← Category.id_comp ((affine p).map f ≫ g)]

instance : (affine p).IsCoverDense (topology J) where
  is_cover T U g := by
    refine J.superset_covering ?_ (J.top_mem _)
    intro V f _
    exact Presieve.in_coverByImage (affine p) ((affine p).map f ≫ g)

theorem push_iff {U : Aff p} (S : Sieve U) :
    S.functorPushforward (affine p) ∈ topology J _ ↔ S ∈ J U := by
  constructor
  · intro h
    have hs := h U (𝟙 _)
    rw [Sieve.pullback_id] at hs
    rwa [(Sieve.fullyFaithfulFunctorGaloisCoinsertion (affine p) U).u_l_eq S] at hs
  · intro h V g
    obtain ⟨k, rfl⟩ := (affine p).map_surjective g
    refine J.superset_covering ?_ (J.pullback_stable k h)
    intro W f hf
    exact ⟨W, f ≫ k, 𝟙 _, hf, by rw [Functor.map_comp, Category.id_comp]⟩

instance : (affine p).IsDenseSubsite J (topology J) where
  functorPushforward_mem_iff := push_iff J _

/-- The inverse functor of this equivalence is restriction to actual
affinoid perfectoid tests. -/
def basisEquiv : Sheaf J (Type 1) ≌ Sheaf (topology J) (Type 1) :=
  Functor.IsDenseSubsite.sheafEquiv J (topology J) (affine p) (Type 1)

end Space
end ScottishSixteen.Support.Perf
end
