module
public import LocalPerfectoid.Questions.Q18.Reduction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-! # A large-valued quotient sheaf and descent to the original universe -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

namespace Quot
variable {L K : AbSheaf (S := S)} (f : L ⟶ K)

abbrev subg (X : (Etale S)ᵒᵖ) := (f.hom.app X).hom.range

def arrow {X Y : (Etale S)ᵒᵖ} (a : X ⟶ Y) :
    (K.obj.obj X ⧸ subg f X) →+ (K.obj.obj Y ⧸ subg f Y) :=
  QuotientAddGroup.map _ _ (K.obj.map a).hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.obj.map a x, NatTrans.naturality_apply f.hom a x⟩)

def presheaf : (Etale S)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (K.obj.obj X ⧸ subg f X)
  map a := AddCommGrpCat.ofHom (arrow f a)
  map_id X := by
    ext x
    change QuotientAddGroup.mk' (subg f X) (K.obj.map (𝟙 X) x) = QuotientAddGroup.mk' (subg f X) x
    rw [K.obj.map_id, AddCommGrpCat.id_apply]
  map_comp {X Y Z} a b := by
    ext x
    change QuotientAddGroup.mk' (subg f Z) (K.obj.map (a ≫ b) x) =
      QuotientAddGroup.mk' (subg f Z) (K.obj.map b (K.obj.map a x))
    rw [K.obj.map_comp, AddCommGrpCat.comp_apply]

def pro : K.obj ⟶ presheaf f where
  app X := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (subg f X))
  naturality _ _ _ := rfl

abbrev up := AddCommGrpCat.uliftFunctor.{1, 0}

abbrev big : Sheaf (etaleSite S) AddCommGrpCat.{1} :=
  (presheafToSheaf (etaleSite S) _).obj (presheaf f ⋙ up)

abbrev η := toSheafify (etaleSite S) (presheaf f ⋙ up)

abbrev bigMap : (sheafCompose (etaleSite S) up).obj K ⟶ big f :=
  ObjectProperty.homMk (Functor.whiskerRight (pro f) up ≫ η f)

abbrev group (U : Etale S) := (big f).obj.obj (op U)

def q (U : Etale S) : Sections K U →+ group f U :=
  ((bigMap f).hom.app (op U)).hom.comp AddEquiv.ulift.symm.toAddMonoidHom

theorem natural (a : V ⟶ U) (z : Sections K U) :
    q f V (K.obj.map a.op z) = (big f).obj.map a.op (q f U z) :=
  NatTrans.naturality_apply (bigMap f).hom a.op (ULift.up z)

theorem kill (w : Sections L U) : q f U (f.hom.app (op U) w) = 0 := by
  have he : (pro f).app (op U) (f.hom.app (op U) w) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, rfl⟩
  change (η f).app (op U) (ULift.up ((pro f).app (op U) (f.hom.app (op U) w))) = 0
  rw [he]
  exact map_zero _

theorem kernel (z : Sections K U) (h : q f U z = 0) :
    Presheaf.imageSieve f.hom z ∈ etaleSite S U := by
  have hc := Presheaf.equalizerSieve_mem (etaleSite S) (η f)
    (ULift.up ((pro f).app (op U) z)) (0 : (presheaf f ⋙ up).obj (op U))
    (h.trans (map_zero _).symm)
  refine (etaleSite S).superset_covering ?_ hc
  intro V a ha
  have he : (presheaf f).map a.op ((pro f).app (op U) z) =
      (presheaf f).map a.op 0 := congrArg ULift.down ha
  rw [map_zero] at he
  exact (QuotientAddGroup.eq_zero_iff (N := subg f (op V)) (K.obj.map a.op z)).mp he

def repSieve {U : Etale S} (z : group f U) : Sieve U where
  arrows V a := ∃ t, q f V t = (big f).obj.map a.op z
  downward_closed := by
    rintro V W a ⟨t, ht⟩ b
    exact ⟨K.obj.map b.op t, by
      rw [natural, ht, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]⟩

theorem rep_cover (z : group f U) : repSieve f z ∈ etaleSite S U := by
  have hc := Presheaf.imageSieve_mem (etaleSite S) (η f) (U := op U) z
  refine (etaleSite S).superset_covering ?_ hc
  rintro V a ⟨v, hv⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective (subg f (op V)) v.down
  have he : ULift.up ((pro f).app (op V) t) = v := ULift.ext ht
  exact ⟨t, (congrArg ((η f).app (op V)) he).trans hv⟩

end Quot
end ScottishEighteen.Affinoid.Site
end
