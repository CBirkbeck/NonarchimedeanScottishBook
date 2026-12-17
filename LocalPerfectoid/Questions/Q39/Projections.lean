module

public import LocalPerfectoid.Questions.Q39.Opens
public import LocalPerfectoid.Questions.Q39.Inverse
public import LocalPerfectoid.Questions.Q39.Directed

/-! # Cohomology on the opens of a surjective inverse system

Use the whole space at a stage to which the given compact open does
not yet descend. This gives transition maps before any choices of a
stage of descent. At sufficiently late stages the Mayer–Vietoris
sequences are compatible.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Continuity
open CategoryTheory TopologicalSpace Filter Inverse
open scoped Classical
universe u v

/-- A system of surjective projections on which every compact open
descends. The order increases with refinement. -/
structure Projections (X : TopCat.{u}) (ι : Type v) [Preorder ι] where
  Y : ι → TopCat.{u}
  p : ∀ i, X ⟶ Y i
  t : ∀ {i j : ι}, i ≤ j → (Y j ⟶ Y i)
  surj : ∀ i, Function.Surjective (p i)
  factor : ∀ {i j} (e : i ≤ j), p j ≫ t e = p i
  opens : ∀ W : CompactOpens X, ∀ᶠ i in atTop, Descends (p i) W.toOpens

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι] (D : Projections X ι)

namespace Projections

theorem fac {i j : ι} (e : i ≤ j) (x : X) : D.t e (D.p j x) = D.p i x :=
  ConcreteCategory.congr_hom (D.factor e) x

theorem comp {i j k : ι} (e : i ≤ j) (g : j ≤ k) :
    D.t g ≫ D.t e = D.t (e.trans g) := by
  apply TopCat.ext
  intro y
  obtain ⟨x, rfl⟩ := D.surj k y
  change D.t e (D.t g (D.p k x)) = _
  rw [D.fac, D.fac, D.fac]

theorem id (i : ι) : D.t (le_refl i) = 𝟙 (D.Y i) := by
  apply TopCat.ext
  intro y
  obtain ⟨x, rfl⟩ := D.surj i y
  exact D.fac _ x

abbrev W (U : CompactOpens X) (i : ι) := stageOpen (D.p i) U.toOpens

theorem tr {i j : ι} (e : i ≤ j) (U : CompactOpens X) :
    D.W U j ≤ (Opens.map (D.t e)).obj (D.W U i) :=
  stageOpen_factor (D.surj j) _ (D.t e).hom.continuous (D.fac e) _

theorem cone (i : ι) (U : CompactOpens X) :
    U.toOpens ≤ (Opens.map (D.p i)).obj (D.W U i) :=
  stageOpen_le _ _

theorem mono {i : ι} {U V : CompactOpens X} (h : U ≤ V)
    (hu : Descends (D.p i) U.toOpens) : D.W U i ≤ D.W V i :=
  stageOpen_mono (D.surj i) hu h

theorem later {i j : ι} (g : i ≤ j) {U : Opens X} (hu : Descends (D.p i) U) :
    Descends (D.p j) U :=
  hu.factor _ (D.t g).hom.continuous (D.fac g)

end Projections

/-- Abelian sheaves and their transition morphisms. -/
structure Coefficients (D : Projections X ι) where
  F : ∀ i, Ab (D.Y i)
  a : ∀ {i j} (e : i ≤ j), F i ⟶ (push (D.t e)).obj (F j)
  id : ∀ i, HEq (a (le_refl i)) (𝟙 (F i))
  comp : ∀ {i j k} (e : i ≤ j) (g : j ≤ k),
    HEq (compose _ _ (a e) (a g)) (a (e.trans g))

namespace Coefficients

variable {D} (C : Coefficients D)

def family (q : ℕ) (U : CompactOpens X) : Family.{u, v} ι where
  G i := (C.F i).H' q (D.W U i)
  tr _ _ e := Inverse.pull _ (C.a e) q (D.tr e U)
  id i z := by
    exact (DFunLike.congr_fun (pull_congr _ _ (D.id i) (C.id i) q
      (D.tr (le_refl i) U) le_rfl) z).trans (pull_id _ _ _ _)
  comp i j k e g z := pull_comp_of_eq _ _ (C.a e) (C.a g) (D.comp e g)
    (C.comp e g) q (D.tr e U) (D.tr g U) (D.tr (e.trans g) U) z

end Coefficients
end ScottishThirtyNine.Continuity
end
