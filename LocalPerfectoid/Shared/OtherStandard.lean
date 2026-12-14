module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.KanExtension
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Refinement
public import TauCeti.CategoryTheory.Sites.IsSheafForTrans
public import TauCeti.CategoryTheory.Sites.IsSheafFor

/-!
# Independence of the standard-cover criterion from integral elements

We conjugate restriction morphisms for formal refinements to the canonical
morphisms of completed rational localizations. This works with any functor
to types, in particular the functor of continuous homomorphisms out of any
complete separated topological ring.
-/

@[expose] public section
namespace LocalPerfectoid.IntegralChoice
noncomputable section
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Opposite
universe v w

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {B : Subring A} (hB : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
  (G : TauCeti.TopCommRingCat.isCompleteSeparated.{v}.FullSubcategory ⥤ Type w)

def OpenSpan (p : Presentation P) := IsOpen (Ideal.span (p.num : Set A) : Set A)

lemma open_meet {p q : Presentation P} (hp : OpenSpan p) (hq : OpenSpan q) :
    OpenSpan (p.commonRefinement q) := by
  classical
  rw [OpenSpan, Presentation.commonRefinement_num]
  exact P.isOpen_span_insert_mul_insert hp hq

omit [IsTopologicalRing A] in
lemma meet_eq (B : Subring A) (p q : Presentation P) :
    spaBasicOpen B p.num p.den ⊓ spaBasicOpen B q.num q.den =
      spaBasicOpen B (p.commonRefinement q).num (p.commonRefinement q).den := by
  apply SetLike.ext
  intro v
  simp only [Opens.mem_inf,mem_spaBasicOpen,rationalSubset_commonRefinement,Set.mem_inter_iff]

def iso (hB : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a) (p : Presentation P) (hp : OpenSpan p)
    {W : Opens ↥(spa B)} (e : W = spaBasicOpen B p.num p.den) :
    (presentationLimitPresheaf P B).obj (op W) ≅ p.completionLocObj :=
  eqToIso (congrArg (fun U => (presentationLimitPresheaf P B).obj (op U)) e) ≪≫
    eqToIso (presentationLimitPresheaf_obj P B _) ≪≫ presentationLimitRationalIso B hB p hp

include hB in
lemma natural {p q : Presentation P} (hp : OpenSpan p) (hq : OpenSpan q) (h : p ≤ q)
    {W U : Opens ↥(spa B)} (e : W = spaBasicOpen B p.num p.den)
    (e' : U = spaBasicOpen B q.num q.den) (hl : U ≤ W) :
    (presentationLimitPresheaf P B).map (homOfLE hl).op ≫ (iso hB q hq e').hom =
      (iso hB p hp e).hom ≫ Presentation.restrictionHom h := by
  subst W U
  have hn := presentationLimitRationalIso_inv_comp_map_comp_hom B hB p q hp hq hl
  rw [Iso.inv_comp_eq] at hn
  simp only [iso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
    presentationLimitPresheaf_map, Category.assoc, eqToHom_trans_assoc]
  rw [restrictionHom_eq_homOfRationalSubsetSubset B hB h, ← hn]

def equiv (hB : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
    (G : TauCeti.TopCommRingCat.isCompleteSeparated.{v}.FullSubcategory ⥤ Type w)
    (p : Presentation P) (hp : OpenSpan p)
    {W : Opens ↥(spa B)} (e : W = spaBasicOpen B p.num p.den) :
    (presentationLimitPresheaf P B ⋙ G).obj (op W) ≃ G.obj p.completionLocObj :=
  (G.mapIso (iso hB p hp e)).toEquiv

include hB in
lemma equiv_map {p q : Presentation P} (hp : OpenSpan p) (hq : OpenSpan q) (h : p ≤ q)
    {W U : Opens ↥(spa B)} (e : W = spaBasicOpen B p.num p.den)
    (e' : U = spaBasicOpen B q.num q.den) (hl : U ≤ W)
    (x : (presentationLimitPresheaf P B ⋙ G).obj (op W)) :
    equiv hB G q hq e' ((presentationLimitPresheaf P B ⋙ G).map (homOfLE hl).op x) =
      G.map (Presentation.restrictionHom h) (equiv hB G p hp e x) := by
  simp only [equiv, Iso.toEquiv_fun, Functor.mapIso_hom, Functor.comp_map,
    ← Functor.map_comp_apply, natural hB hp hq h e e' hl]

/-- The gluing assertion on a diagram of refinements uses only the base ring. -/
def Glues {ι : Type*} (p : Presentation P) (q : ι → Presentation P)
    (h : ∀ i, p ≤ q i) : Prop :=
  ∀ x : ∀ i, G.obj (q i).completionLocObj,
  (∀ i j, G.map (Presentation.restrictionHom ((q i).le_commonRefinement_left (q j))) (x i) =
    G.map (Presentation.restrictionHom ((q i).le_commonRefinement_right (q j))) (x j)) →
  ∃! y : G.obj p.completionLocObj, ∀ i, G.map (Presentation.restrictionHom (h i)) y = x i

include hB in
theorem iff_glues {ι : Type*} (p : Presentation P) (q : ι → Presentation P)
    (hp : OpenSpan p) (hq : ∀ i, OpenSpan (q i)) (h : ∀ i, p ≤ q i)
    {W : Opens ↥(spa B)} {U : ι → Opens ↥(spa B)}
    (e : W = spaBasicOpen B p.num p.den)
    (e' : ∀ i, U i = spaBasicOpen B (q i).num (q i).den) (hl : ∀ i, U i ≤ W) :
    (Presieve.ofArrows U fun i => homOfLE (hl i)).IsSheafFor
      (presentationLimitPresheaf P B ⋙ G) ↔ Glues G p q h := by
  have e'' (i j : ι) : U i ⊓ U j = spaBasicOpen B
      ((q i).commonRefinement (q j)).num ((q i).commonRefinement (q j)).den := by
    rw [e' i,e' j,meet_eq]
  have left (i j : ι) := equiv_map hB G (hq i) (open_meet (hq i) (hq j))
    ((q i).le_commonRefinement_left (q j)) (e' i) (e'' i j) inf_le_left
  have right (i j : ι) := equiv_map hB G (hq j) (open_meet (hq i) (hq j))
    ((q i).le_commonRefinement_right (q j)) (e' j) (e'' i j) inf_le_right
  have rest (i : ι) := equiv_map hB G hp (hq i) (h i) e (e' i) (hl i)
  rw [Presieve.isSheafFor_arrows_iff]
  refine ⟨fun hs x hx => ?_,fun hs x hx => ?_⟩
  · obtain ⟨y,hy,hu⟩ := hs (fun i => (equiv hB G (q i) (hq i) (e' i)).symm (x i))
      ((Presieve.Arrows.compatible_homOfLE_iff hl _).mpr (fun i j =>
        (equiv hB G _ (open_meet (hq i) (hq j)) (e'' i j)).injective (by
          rw [left i j,right i j,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hx])))
    refine ⟨equiv hB G p hp e y, fun i => ?_, fun z hz => ?_⟩
    · rw [← rest i,hy,Equiv.apply_symm_apply]
    have hzy := hu ((equiv hB G p hp e).symm z) fun i =>
      (equiv hB G (q i) (hq i) (e' i)).injective (by
        rw [rest i,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hz])
    rw [← hzy,Equiv.apply_symm_apply]
  · obtain ⟨y,hy,hu⟩ := hs (fun i => equiv hB G (q i) (hq i) (e' i) (x i)) fun i j => by
      rw [← left i j,← right i j,(Presieve.Arrows.compatible_homOfLE_iff hl x).mp hx i j]
    refine ⟨(equiv hB G p hp e).symm y, fun i =>
      (equiv hB G (q i) (hq i) (e' i)).injective ?_,fun z hz => ?_⟩
    · rw [rest i,Equiv.apply_symm_apply,hy]
    rw [← hu (equiv hB G p hp e z) (fun i => by rw [← rest i,hz]),Equiv.symm_apply_apply]


def rep (P : PairOfDefinition A) {T : Finset A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) : Presentation P :=
  ⟨T,s,P.hasDenominatorPower_of_isOpen_span T s _ hT⟩

variable [IsHuberRing A] {D : Subring A} (hD : IsRingOfIntegralElements D)

include hB hD in
/-- The sheaf condition for one choice of integral elements implies gluing
for the standard covers of every rational open for a second choice. -/
theorem standard (hs : Presieve.IsSheaf (Opens.grothendieckTopology ↥(spa D))
      (presentationLimitPresheaf P D ⋙ G))
    {S : Finset A} (hS : Ideal.span (S : Set A) = ⊤)
    {W : Opens ↥(spa B)} (hW : W ∈ spaRationalOpens B) :
    (Presieve.ofArrows (fun s : S => W ⊓ spaBasicOpen B S s)
      fun _ => homOfLE inf_le_left).IsSheafFor (presentationLimitPresheaf P B ⋙ G) := by
  obtain ⟨T,t,hT,rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  have ho : IsOpen (Ideal.span (S : Set A) : Set A) := by rw [hS]; exact isOpen_univ
  let p := rep P hT t
  let q (s : S) := rep P ho s
  let r (s : S) := p.commonRefinement (q s)
  have hp : OpenSpan p := hT
  have hr (s : S) : OpenSpan (r s) := open_meet hp (show OpenSpan (q s) from ho)
  have hl (s : S) : p ≤ r s := p.le_commonRefinement_left _
  apply (iff_glues hB G p r hp hr hl rfl (fun s => meet_eq B p (q s))
    (fun _ => inf_le_left)).mpr
  apply (iff_glues hD.isPowerBounded_of_mem G p r hp hr hl rfl
    (fun s => meet_eq D p (q s)) (fun _ => inf_le_left)).mp
  rw [Presieve.isSheafFor_iff_generate]
  apply hs
  intro v hv
  obtain ⟨s, hs, hv'⟩ := mem_rationalSubset_of_span_eq_top_of_mem_spa D hS v.property
  exact ⟨spaBasicOpen D p.num p.den ⊓ spaBasicOpen D S s,homOfLE inf_le_left,
    ⟨_,𝟙 _,_,Presieve.ofArrows.mk (⟨s,hs⟩ : S),Category.id_comp _⟩,
    hv,mem_spaBasicOpen.mpr hv'⟩

include hD in
/-- A standard refinement and separatedness on each member of the given
cover give gluing for any rational cover of the whole spectrum. -/
theorem top_cover [IsHenselian A] (h : IsRingOfIntegralElements B)
    (hs : Presieve.IsSheaf (Opens.grothendieckTopology ↥(spa D))
      (presentationLimitPresheaf P D ⋙ G))
    {W : Opens ↥(spa B)} (hW : W = ⊤) {ι : Type*} {U : ι → Opens ↥(spa B)}
    (hU : ∀ i, U i ∈ spaRationalOpens B) (hcov : ⨆ i, U i = W) :
    (Presieve.ofArrows U fun i => homOfLE ((le_iSup U i).trans_eq hcov)).IsSheafFor
      (presentationLimitPresheaf P B ⋙ G) := by
  subst W
  obtain ⟨S, hS, hSU⟩ := exists_span_eq_top_forall_rationalSubset_subset_of_isOpen_of_iUnion_eq_univ
    B h (fun i => (U i : Set ↥(spa B))) (fun i => (U i).isOpen) (by
      rw [← Opens.coe_iSup, hcov, Opens.coe_top])
  refine Presieve.isSheafFor_ofArrows_of_factorsThru _
    (fun i => Presieve.ofArrows (fun f : S => U i ⊓ spaBasicOpen B S f)
      fun _ => homOfLE inf_le_left)
    (fun i => (standard h.isPowerBounded_of_mem G hD hs hS (hU i)).isSeparatedFor)
    (S := Presieve.ofArrows (fun f : S => ⊤ ⊓ spaBasicOpen B S f) fun _ => homOfLE inf_le_left)
    (standard h.isPowerBounded_of_mem G hD hs hS (top_mem_spaRationalOpens B))
    (fun V g hg => ?_) fun i Z g hg => ?_
  · obtain ⟨f⟩ := hg
    obtain ⟨i, hi⟩ := hSU f f.property
    exact ⟨U i, homOfLE fun v hv => hi (mem_spaBasicOpen.mp hv.2), homOfLE le_top,
      Presieve.ofArrows.mk i, rfl⟩
  · obtain ⟨f⟩ := hg
    exact ⟨_, homOfLE (inf_le_inf_right _ le_top), homOfLE inf_le_left, Presieve.ofArrows.mk f,
      rfl⟩

end
end LocalPerfectoid.IntegralChoice
