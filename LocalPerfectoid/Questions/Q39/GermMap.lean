module

public import LocalPerfectoid.Questions.Q39.Inverse
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Gluing morphisms of abelian sheaves from maps of stalks

For a continuous map, suppose homomorphisms on the stalks take sections
to families of germs which are locally represented by sections. These
homomorphisms determine a unique morphism into the direct image. Equality
on stalks suffices to check compatibility with composition, including
when the underlying continuous maps agree only propositionally.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.GermMap

open CategoryTheory TopologicalSpace Opposite Inverse

universe u

variable {X Y Z : TopCat.{u}} {F : Ab X} {G : Ab Y} {H : Ab Z}

abbrev Stalk (F : Ab X) (x : X) :=
  ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.obj x)

abbrev germ (F : Ab X) (U : Opens X) (x : X) (hx : x ∈ U) :
    F.obj.obj (op U) →+ Stalk F x :=
  (TopCat.Presheaf.germ F.obj U x hx).hom

theorem section_ext (F : Ab X) (U : Opens X) {s t : F.obj.obj (op U)}
    (h : ∀ x (hx : x ∈ U), germ F U x hx s = germ F U x hx t) : s = t :=
  TopCat.Presheaf.section_ext (X := X) F U s t h

theorem germ_res (F : Ab X) {U V : Opens X} (i : V ⟶ U) (x : X) (hx : x ∈ V)
    (s : F.obj.obj (op U)) :
    germ F V x hx (F.obj.map i.op s) = germ F U x (i.le hx) s :=
  TopCat.Presheaf.germ_res_apply F.obj i x hx s

/-- A locally representable family of germs is a section. -/
theorem exists_section (F : Ab X) (U : Opens X) (p : ∀ x : X, x ∈ U → Stalk F x)
    (h : ∀ x ∈ U, ∃ (V : Opens X) (i : V ≤ U) (_ : x ∈ V) (s : F.obj.obj (op V)),
      ∀ y (hy : y ∈ V), germ F V y hy s = p y (i hy)) :
    ∃ s : F.obj.obj (op U), ∀ x (hx : x ∈ U), germ F U x hx s = p x hx := by
  choose V i hv s hs using fun x : U ↦ h x x.property
  have hc : U ≤ iSup V := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hv ⟨x, hx⟩⟩
  have he : TopCat.Presheaf.IsCompatible F.obj V s := by
    intro x y
    apply section_ext F
    intro z hz
    rw [germ_res, germ_res, hs, hs]
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := X) F V U
    (fun x ↦ homOfLE (i x)) hc s he
  refine ⟨t, fun x hx ↦ ?_⟩
  let y : U := ⟨x, hx⟩
  refine (germ_res F (homOfLE (i y)) x (hv y) t).symm.trans ?_
  rw [ht]
  exact hs y x (hv y)

variable (f : Y ⟶ X) (e : ∀ y : Y, Stalk F (f y) →+ Stalk G y)

/-- Local representability of a family of stalk maps. -/
def Local : Prop :=
  ∀ (U : Opens X) (s : F.obj.obj (op U)) (y : Y), f y ∈ U →
    ∃ (V : Opens Y) (i : V ≤ (Opens.map f).obj U) (_ : y ∈ V) (t : G.obj.obj (op V)),
      ∀ z (hz : z ∈ V), germ G V z hz t = e z (germ F U (f z) (i hz) s)

/-- The sectionwise formula characterizing the glued morphism. -/
def Realizes (a : F ⟶ (push f).obj G) : Prop :=
  ∀ (U : Opens X) (s : F.obj.obj (op U)) (y : Y) (hy : f y ∈ U),
    germ G ((Opens.map f).obj U) y hy (a.hom.app (op U) s) = e y (germ F U (f y) hy s)

variable (h : Local f e)

include h in
theorem exists_image (U : Opens X) (s : F.obj.obj (op U)) :
    ∃ t : G.obj.obj (op ((Opens.map f).obj U)), ∀ y (hy : f y ∈ U),
      germ G ((Opens.map f).obj U) y hy t = e y (germ F U (f y) hy s) :=
  exists_section G _ (fun y hy ↦ e y (germ F U (f y) hy s)) (h U s)

/-- The induced map on sections. -/
def image (U : Opens X) : F.obj.obj (op U) →+ G.obj.obj (op ((Opens.map f).obj U)) where
  toFun s := (exists_image f e h U s).choose
  map_zero' := by
    apply section_ext G
    intro y hy
    rw [(exists_image f e h U 0).choose_spec y hy, map_zero, map_zero, map_zero]
  map_add' s t := by
    apply section_ext G
    intro y hy
    rw [(exists_image f e h U (s + t)).choose_spec y hy, map_add, map_add, map_add,
      (exists_image f e h U s).choose_spec y hy, (exists_image f e h U t).choose_spec y hy]

theorem germ_image (U : Opens X) (s : F.obj.obj (op U)) (y : Y) (hy : f y ∈ U) :
    germ G ((Opens.map f).obj U) y hy (image f e h U s) = e y (germ F U (f y) hy s) :=
  (exists_image f e h U s).choose_spec y hy

theorem image_res {U V : Opens X} (i : V ⟶ U) (s : F.obj.obj (op U)) :
    image f e h V (F.obj.map i.op s) =
      G.obj.map ((Opens.map f).map i).op (image f e h U s) := by
  apply section_ext G
  intro y hy
  refine (germ_image f e h V _ y hy).trans ?_
  refine (congrArg (e y) (germ_res F i (f y) hy s)).trans ?_
  exact ((germ_res G ((Opens.map f).map i) y hy (image f e h U s)).trans
    (germ_image f e h U s y (i.le hy))).symm

/-- The morphism determined by the locally representable maps of stalks. -/
def glue : F ⟶ (push f).obj G where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom (image f e h U.unop)
      naturality := by
        intro U V i
        apply AddCommGrpCat.ext
        intro s
        exact image_res f e h i.unop s }

theorem germ_glue : Realizes f e (glue f e h) := germ_image f e h

theorem unique {a b : F ⟶ (push f).obj G} (ha : Realizes f e a) (hb : Realizes f e b) :
    a = b := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply section_ext G ((Opens.map f).obj U.unop)
  exact fun y hy ↦ (ha U.unop s y hy).trans (hb U.unop s y hy).symm

theorem glue_unique (a : F ⟶ (push f).obj G) (ha : Realizes f e a) : a = glue f e h :=
  unique f e ha (germ_glue f e h)

theorem unique_of_eq {f' : Y ⟶ X} (ef : f = f')
    {e' : ∀ y : Y, Stalk F (f' y) →+ Stalk G y} (he : ∀ y, HEq (e y) (e' y))
    {a : F ⟶ (push f).obj G} {a' : F ⟶ (push f').obj G}
    (ha : Realizes f e a) (ha' : Realizes f' e' a') : HEq a a' := by
  subst f'
  have hi : e = e' := funext fun y ↦ eq_of_heq (he y)
  subst e'
  exact heq_of_eq (unique f e ha ha')

theorem realizes_id (F : Ab X) :
    Realizes (𝟙 X) (F := F) (G := F) (fun x ↦ AddMonoidHom.id (Stalk F x)) (𝟙 F) :=
  fun _ _ _ _ ↦ rfl

theorem glue_id_of_eq {f : X ⟶ X} {e : ∀ x : X, Stalk F (f x) →+ Stalk F x}
    (h : Local f e) (hf : f = 𝟙 X) (he : ∀ x, HEq (e x) (AddMonoidHom.id (Stalk F x))) :
    HEq (glue f e h) (𝟙 F) :=
  unique_of_eq f e hf he (germ_glue f e h) (realizes_id F)

variable (g : Z ⟶ Y) (d : ∀ z : Z, Stalk G (g z) →+ Stalk H z)

theorem realizes_comp {a : F ⟶ (push f).obj G} {b : G ⟶ (push g).obj H}
    (ha : Realizes f e a) (hb : Realizes g d b) :
    Realizes (g ≫ f) (fun z ↦ (d z).comp (e (g z))) (compose f g a b) := by
  intro U s z hz
  exact (hb ((Opens.map f).obj U) (a.hom.app (op U) s) z hz).trans
    (congrArg (d z) (ha U s (g z) hz))

/-- Compatibility with composition over propositionally equal maps of
spaces. Heterogeneous equality avoids transports in the coefficient sheaf. -/
theorem glue_comp_of_eq (hd : Local g d) {r : Z ⟶ X}
    {w : ∀ z : Z, Stalk F (r z) →+ Stalk H z} (hw : Local r w) (hr : g ≫ f = r)
    (he : ∀ z, HEq ((d z).comp (e (g z))) (w z)) :
    HEq (compose f g (glue f e h) (glue g d hd)) (glue r w hw) :=
  unique_of_eq (g ≫ f) _ hr he
    (realizes_comp f e g d (germ_glue f e h) (germ_glue g d hd)) (germ_glue r w hw)

/-- The induced map on stalks of a morphism to a direct image. -/
def induced (a : F ⟶ (push f).obj G) (y : Y) : Stalk F (f y) →+ Stalk G y :=
  (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f y)).map a.hom) ≫
    TopCat.Presheaf.stalkPushforward _ f G.obj y).hom

theorem realizes_induced (a : F ⟶ (push f).obj G) : Realizes f (induced f a) a := by
  intro U s y hy
  have ht := TopCat.Presheaf.stalkFunctor_map_germ_apply U (f y) hy a.hom s
  have he := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} f G.obj U y hy)
    (a.hom.app (op U) s)
  exact he.symm.trans (congrArg (TopCat.Presheaf.stalkPushforward _ f G.obj y) ht.symm)

theorem induced_glue (y : Y) : induced f (glue f e h) y = e y := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨U, hy, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj (x := f y) t
  exact (realizes_induced f (glue f e h) U s y hy).symm.trans (germ_glue f e h U s y hy)

theorem induced_ext {a b : F ⟶ (push f).obj G} (he : ∀ y, induced f a y = induced f b y) :
    a = b := by
  have h₁ := realizes_induced f a
  rw [show induced f a = induced f b from funext he] at h₁
  exact unique f _ h₁ (realizes_induced f b)

end ScottishThirtyNine.GermMap
end
