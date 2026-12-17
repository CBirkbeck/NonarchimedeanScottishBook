module

public import LocalPerfectoid.Questions.Q39.Projections
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Local cohomology comparison from the comparison on stalks

A germ is represented on an ordinary open at a model. After pulling
back to the limit, shrink to a compact open and go to a model to
which that compact open descends. The same operation turns eventual
vanishing of a germ into vanishing on a compact neighbourhood at every
sufficiently late stage.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Continuity

open CategoryTheory TopologicalSpace Filter Inverse Opposite TauCeti.CategoryTheory

universe u v

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι] {D : Projections X ι}

namespace Projections

/-- If a compact open descends, an inclusion in a cylinder descends
to the same inclusion on every common refinement. -/
theorem cylinder (D : Projections X ι) {i j : ι} (e : i ≤ j)
    {U : CompactOpens X} {V : Opens (D.Y i)} (hu : Descends (D.p j) U.toOpens)
    (h : U.toOpens ≤ (Opens.map (D.p i)).obj V) :
    D.W U j ≤ (Opens.map (D.t e)).obj V := by
  intro y hy
  obtain ⟨x, rfl⟩ := D.surj j y
  change D.t e (D.p j x) ∈ V
  rw [D.fac]
  have hx : x ∈ D.p j ⁻¹' (D.W U j : Set _) := hy
  rw [show D.p j ⁻¹' (D.W U j : Set _) = (U.toOpens : Set X) from hu.preimage] at hx
  exact h hx

end Projections

namespace Coefficients

/-- A compact neighbourhood inside two given opens. -/
private theorem shrink [PrespectralSpace X] {x : X} {U V : Opens X}
    (hu : x ∈ U) (hv : x ∈ V) :
    ∃ W : CompactOpens X, x ∈ W ∧ W.toOpens ≤ U ∧ W.toOpens ≤ V := by
  obtain ⟨s, ⟨ho, hc⟩, hx, hs⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    (show x ∈ U ⊓ V from ⟨hu, hv⟩) (U ⊓ V).isOpen
  exact ⟨⟨⟨s, hc⟩, ho⟩, hx, fun _ h ↦ (hs h).1, fun _ h ↦ (hs h).2⟩

variable (C : Coefficients D)
  {F : Ab X} (b : ∀ i, C.F i ⟶ (push (D.p i)).obj F)

/-- Every germ on the limit is represented by a section on some model. -/
def GermLift : Prop :=
  ∀ (x : X) (y : ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.obj x)),
  ∃ (i : ι) (A : Opens (D.Y i))
    (h : D.p i x ∈ A) (s : (C.F i).obj.obj (op A)),
    TopCat.Presheaf.germ F.obj ((Opens.map (D.p i)).obj A) x h ((b i).hom.app (op A) s) = y

/-- A germ with zero image on the limit is zero on some refinement. -/
def GermKernel : Prop :=
  ∀ (x : X) (i : ι) (A : Opens (D.Y i)) (h : D.p i x ∈ A)
    (s : (C.F i).obj.obj (op A)),
    TopCat.Presheaf.germ F.obj ((Opens.map (D.p i)).obj A) x h ((b i).hom.app (op A) s) = 0 →
    ∃ (j : ι) (e : i ≤ j),
      TopCat.Presheaf.germ (C.F j).obj ((Opens.map (D.t e)).obj A) (D.p j x)
        (show D.t e (D.p j x) ∈ A by rw [D.fac]; exact h) ((C.a e).hom.app (op A) s) = 0

/-- Local vanishing of a positive-degree class from a single model. -/
theorem positive [PrespectralSpace X] (p : ℕ) (W : CompactOpens X) (i : ι)
    (z : (C.F i).H' (p + 1) (D.W W i)) (x : X) (hx : x ∈ W) :
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∀ᶠ j in atTop, ∀ (g : i ≤ j) (hu : Descends (D.p j) U.toOpens),
        Mayer.res (C.F j) (p + 1) (D.mono h hu)
          (Inverse.pull _ (C.a g) (p + 1) (D.tr g W) z) = 0 := by
  obtain ⟨A, ha, hxA, hz⟩ := Mayer.local_zero (C.F i) p z (D.p i x) (D.cone i W hx)
  obtain ⟨U, hxU, h, hU⟩ := shrink (U := W.toOpens) (V := (Opens.map (D.p i)).obj A) hx hxA
  refine ⟨U, h, hxU, Eventually.of_forall ?_⟩
  intro j g hu
  rw [pull_square _ (C.a g) _ (D.tr g W) (D.cylinder g hu hU) ha]
  have he : Mayer.res (C.F i) (p + 1) ha z = 0 := hz
  rw [he, map_zero]

/-- Equal germs in degree zero yield an equality in cohomology
on an ordinary neighbourhood. -/
private theorem local_eq (G : Ab X) {x : X} {U V : Opens X} (hu : x ∈ U) (hv : x ∈ V)
    (s : G.H' 0 U) (t : G.H' 0 V)
    (h : TopCat.Presheaf.germ G.obj U x hu (cohomologyZeroSectionsEquiv G U s) =
      TopCat.Presheaf.germ G.obj V x hv (cohomologyZeroSectionsEquiv G V t)) :
    ∃ (A : Opens X) (u : A ≤ U) (v : A ≤ V),
      x ∈ A ∧ Mayer.res G 0 u s = Mayer.res G 0 v t := by
  obtain ⟨A, hx, u, v, he⟩ := TopCat.Presheaf.germ_eq G.obj x hu hv _ _ h
  refine ⟨A, u.le, v.le, hx, (cohomologyZeroSectionsEquiv G A).injective ?_⟩
  exact (cohomologyZeroSectionsEquiv_naturality_left G u s).trans
    (he.trans (cohomologyZeroSectionsEquiv_naturality_left G v t).symm)

private theorem sections_all {Y : TopCat.{u}} (p : X ⟶ Y)
    {G : Ab Y} (a : G ⟶ (push p).obj F) {U : Opens Y} (z : G.H' 0 U) :
    cohomologyZeroSectionsEquiv F ((Opens.map p).obj U)
        (Inverse.pull p a 0 (U := U) (V := (Opens.map p).obj U) le_rfl z) =
      a.hom.app (op U) (cohomologyZeroSectionsEquiv G U z) := by
  refine (Inverse.sections _ a _ z).trans ?_
  exact ConcreteCategory.congr_hom (F.obj.map_id (op ((Opens.map p).obj U))) _

variable (hb : ∀ {i j} (g : i ≤ j),
  HEq (compose (D.t g) (D.p j) (C.a g) (b j)) (b i))

include hb in
/-- Local lifting of degree-zero cohomology from surjectivity on germs. -/
theorem lift_zero [PrespectralSpace X] [Nonempty ι] [IsDirectedOrder ι] (hl : C.GermLift b)
    (W : CompactOpens X) (z : F.H' 0 W.toOpens) (x : X) (hx : x ∈ W) :
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∃ (j : ι) (a : (C.F j).H' 0 (D.W U j)),
        Inverse.pull _ (b j) 0 (D.cone j U) a =
          Mayer.res F 0 (show U.toOpens ≤ W.toOpens from h) z := by
  obtain ⟨i, A, hi, s, he⟩ := hl x (TopCat.Presheaf.germ F.obj W.toOpens x hx
    (cohomologyZeroSectionsEquiv F _ z))
  obtain ⟨a, rfl⟩ := (cohomologyZeroSectionsEquiv (C.F i) A).surjective s
  let V := (Opens.map (D.p i)).obj A
  let r := Inverse.pull (D.p i) (b i) 0 (U := A) (V := V) le_rfl a
  have hr : cohomologyZeroSectionsEquiv F V r =
      (b i).hom.app (op A) (cohomologyZeroSectionsEquiv (C.F i) A a) :=
    sections_all _ (b i) a
  obtain ⟨B, u, v, hxB, heq⟩ := local_eq F (U := V) (V := W.toOpens) hi hx r z
    (by rw [hr]; exact he)
  obtain ⟨U, hxU, hU, _⟩ := shrink hxB hxB
  obtain ⟨j, hj, g⟩ := ((D.opens U).and (eventually_ge_atTop i)).exists
  have h : U.toOpens ≤ V := hU.trans u
  have hg : D.W U j ≤ (Opens.map (D.t g)).obj A := D.cylinder g hj h
  refine ⟨U, hU.trans v, hxU, j, Inverse.pull _ (C.a g) 0 hg a, ?_⟩
  rw [pull_comp_of_eq _ _ _ _ (D.factor g) (hb g) _ hg (D.cone j U) h]
  calc
    _ = Mayer.res F 0 hU (Mayer.res F 0 u r) := by
      rw [Mayer.res_comp]
      exact (res_pull _ (b i) _ _ _ _).symm
    _ = _ := by rw [heq, Mayer.res_comp]

/-- If an image vanishes near a point of one model, the restriction
to a compact neighbourhood vanishes at all sufficiently late stages. -/
private theorem zero_from [PrespectralSpace X]
    (W : CompactOpens X) (i : ι) (z : (C.F i).H' 0 (D.W W i))
    (x : X) (hx : x ∈ W) (j : ι) (g : i ≤ j) (A : Opens (D.Y j))
    (hA : D.p j x ∈ A) (u : A ≤ (Opens.map (D.t g)).obj (D.W W i))
    (he : Inverse.pull _ (C.a g) 0 u z = 0) :
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∀ᶠ k in atTop, ∀ (e : i ≤ k) (hu : Descends (D.p k) U.toOpens),
        Mayer.res (C.F k) 0 (D.mono h hu) (Inverse.pull _ (C.a e) 0 (D.tr e W) z) = 0 := by
  obtain ⟨U, hxU, h, hU⟩ := shrink (U := W.toOpens) (V := (Opens.map (D.p j)).obj A) hx hA
  refine ⟨U, h, hxU, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k f e hu
  have hk : D.W U k ≤ (Opens.map (D.t f)).obj A := D.cylinder f hu hU
  refine (res_pull _ (C.a e) 0 (D.tr e W) (D.mono h hu) z).trans ?_
  refine (pull_comp_of_eq _ _ (C.a g) (C.a f) (D.comp g f) (C.comp g f)
    0 u hk ((D.mono h hu).trans (D.tr e W)) z).symm.trans ?_
  rw [he, map_zero]

/-- A zero image in degree zero gives a zero germ. Detection on germs
and a second shrinking give the local kernel condition. -/
theorem kernel_zero [PrespectralSpace X] [Nonempty ι] [IsDirectedOrder ι]
    (hk : C.GermKernel b) (W : CompactOpens X) (i : ι) (z : (C.F i).H' 0 (D.W W i))
    (hz : Inverse.pull _ (b i) 0 (D.cone i W) z = 0) (x : X) (hx : x ∈ W) :
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∀ᶠ k in atTop, ∀ (e : i ≤ k) (hu : Descends (D.p k) U.toOpens),
        Mayer.res (C.F k) 0 (D.mono h hu) (Inverse.pull _ (C.a e) 0 (D.tr e W) z) = 0 := by
  let s := cohomologyZeroSectionsEquiv (C.F i) (D.W W i) z
  let t := (b i).hom.app (op (D.W W i)) s
  have hres : F.obj.map (homOfLE (D.cone i W)).op t = 0 :=
    (Inverse.sections _ (b i) (D.cone i W) z).symm.trans
      ((congrArg (cohomologyZeroSectionsEquiv F W.toOpens) hz).trans (map_zero _))
  have hg : TopCat.Presheaf.germ F.obj ((Opens.map (D.p i)).obj (D.W W i)) x (D.cone i W hx)
      t = 0 := by
    refine (TopCat.Presheaf.germ_res_apply F.obj (homOfLE (D.cone i W)) x hx t).symm.trans ?_
    rw [hres]
    exact map_zero _
  obtain ⟨j, g, hj⟩ := hk x i (D.W W i) (D.cone i W hx) s hg
  let V := (Opens.map (D.t g)).obj (D.W W i)
  have hv : D.p j x ∈ V := by
    change D.t g (D.p j x) ∈ D.W W i
    rw [D.fac]
    exact D.cone i W hx
  let r := Inverse.pull (D.t g) (C.a g) 0 (U := D.W W i) (V := V) le_rfl z
  have hr : cohomologyZeroSectionsEquiv (C.F j) V r =
      (C.a g).hom.app (op (D.W W i)) s :=
    sections_all _ (C.a g) z
  obtain ⟨A, u, v, hA, he⟩ := local_eq (C.F j) hv hv r 0 (by
    rw [hr, map_zero]
    exact hj.trans (map_zero _).symm)
  rw [map_zero] at he
  refine C.zero_from W i z x hx j g A hA u ?_
  exact (res_pull _ (C.a g) 0 (U := D.W W i) (V := V) le_rfl u z).symm.trans he

end Coefficients
end ScottishThirtyNine.Continuity
end
