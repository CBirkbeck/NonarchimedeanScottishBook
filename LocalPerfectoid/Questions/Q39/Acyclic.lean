module
public import LocalPerfectoid.Questions.Q39.AffineSheaf
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

/-! # Higher acyclicity on the special-fibre charts -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry TauCeti.Huber
open scoped Classical
universe v

section Restriction
variable {X Y : TopCat.{v}} {f : X ⟶ Y} (hf : Topology.IsOpenEmbedding f)

/-- Identify the cohomology of an open range with cohomology of the
restriction. This uses the over-site equivalence in Tau Ceti. -/
def rangeCohomology (F : TopCat.Sheaf AddCommGrpCat.{v} Y) (q : ℕ) :
    F.H' q (⟨Set.range f, hf.isOpen_range⟩ : Opens Y) ≅
      ((hf.sheafPullback AddCommGrpCat).obj F).H' q ⊤ :=
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let U : Opens Y := ⟨Set.range f, hf.isOpen_range⟩
  let e := hf.overEquivalence
  haveI : (J.overPullback AddCommGrpCat.{v} U).IsLeftAdjoint :=
    ((Over.forget U).sheafAdjunctionCocontinuous AddCommGrpCat.{v} (J.over U) J).isLeftAdjoint
  haveI : e.inverse.IsDenseSubsite K (J.over U) :=
    Topology.IsOpenEmbedding.isDenseSubsite_overEquivalence_inverse hf
  (J.cohomologyPresheafEvaluationIsoFunctorOverH U q).app F ≪≫
    ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH (J.over U) q
      (isTerminalTop.isTerminalObj e.inverse)).symm ≪≫
      (TauCeti.CategoryTheory.cohomologyPresheafEvaluationIsoSheafCongr (J.over U)
        K e q ⊤).symm).app ((J.overPullback AddCommGrpCat U).obj F) ≪≫
    (CategoryTheory.Sheaf.cohomologyPresheafFunctor K q ⋙
      (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op ⊤)).mapIso
      ((hf.overPullbackSheafCongrIso AddCommGrpCat).app F)


def rangeCohomology' (F : TopCat.Sheaf AddCommGrpCat.{v} Y) (q : ℕ) (U : Opens X) :
    F.H' q (hf.functor.obj U) ≅ ((hf.sheafPullback AddCommGrpCat).obj F).H' q U := by
  let g := U.inclusion'
  have hg : Topology.IsOpenEmbedding g := U.isOpenEmbedding
  have h : Topology.IsOpenEmbedding (g ≫ f) := hf.comp hg
  have h₁ : (⟨Set.range (g ≫ f),h.isOpen_range⟩ : Opens Y) = hf.functor.obj U := by
    apply Opens.ext
    exact (Set.image_eq_range f (U : Set X)).symm
  have h₂ : (⟨Set.range g,hg.isOpen_range⟩ : Opens X) = U :=
    Opens.ext Subtype.range_val
  have e : h.functor ≅ hg.functor ⋙ hf.functor :=
    NatIso.ofComponents (fun V : Opens ((Opens.toTopCat X).obj U) ↦
      eqToIso (Opens.ext (Set.image_image f g V.carrier).symm))
      (fun _ ↦ Subsingleton.elim ..)
  have E : (h.sheafPullback AddCommGrpCat.{v}).obj F ≅
      (hg.sheafPullback AddCommGrpCat).obj ((hf.sheafPullback AddCommGrpCat).obj F) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerRight (NatIso.op e.symm) F.obj)
  exact eqToIso (congrArg (F.H' q) h₁.symm) ≪≫ rangeCohomology h F q ≪≫
    (CategoryTheory.Sheaf.cohomologyPresheafFunctor _ q ⋙
      (CategoryTheory.evaluation _ AddCommGrpCat).obj (op ⊤)).mapIso E ≪≫
    (rangeCohomology hg _ q).symm ≪≫
    eqToIso (congrArg (((hf.sheafPullback AddCommGrpCat).obj F).H' q) h₂)

private theorem affine_acyclic (A : CommRingCat.{v}) (a : A) (q : ℕ) :
    Subsingleton (((SheafOfModules.toSheaf (Spec A).ringCatSheaf).obj
      (SheafOfModules.unit _)).H' (q+1) (PrimeSpectrum.basicOpen a)) :=
  Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
    (tilde (ModuleCat.of A A)) (IsAffineOpen.Spec_basicOpen (R := A) a) q

end Restriction

variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i : Model π}
variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) (d : i.I) {n : ℕ} (hn : n ≠ 0)

set_option maxHeartbeats 750000


theorem thickOpen_basic (a : C d) :
    thickOpen hπ ho d hn (PrimeSpectrum.basicOpen (reduceChart n d a)) = chartOpen d a := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,coord_thickChart hπ ho d hn p,(PrimeSpectrum.mem_basicOpen ..).mp hp⟩
  rintro ⟨p,hp,ha⟩
  obtain ⟨q,hq⟩ := (thickHomeomorph (algebraMap R (C d) π) hn).surjective
    ⟨p,y.special _ _ hp⟩
  have he : PrimeSpectrum.comap (reduceChart n d) q = p := congrArg Subtype.val hq
  have he' : (thickChart hπ ho d hn q).coord d = some p :=
    (coord_thickChart hπ ho d hn q).trans (congrArg some he)
  rw [← he] at ha
  exact ⟨q,(PrimeSpectrum.mem_basicOpen ..).mpr ha,ext_of_coord he' hp⟩

theorem thickOpen_top : thickOpen hπ ho d hn ⊤ = chartOpen d 1 := by
  have h := thickOpen_basic hπ ho d hn 1
  rwa [map_one,PrimeSpectrum.basicOpen_one] at h

/-- The sections over each affine chart are its actual quotient ring. -/
def globalChartIso :
    CommRingCat.of (Thick n d) ≅ CommRingCat.of (sections n (chartOpen d 1)) :=
  StructureSheaf.globalSectionsIso (Thick n d) ≪≫
    (chartComparison hπ ho d hn ⊤).toCommRingCatIso.symm ≪≫
    eqToIso (congrArg (fun U : Opens (Fibre i) ↦ CommRingCat.of (sections n U)) (thickOpen_top hπ ho d hn))

/-- The additive restriction is the underlying abelian sheaf of the
unit module of the affine scheme. -/
def additiveComparison :
    ((thickChart_open hπ ho d hn).sheafPullback AddCommGrpCat).obj (additiveSheaf n i) ≅
      (SheafOfModules.toSheaf (Spec (CommRingCat.of (Thick n d))).ringCatSheaf).obj
        (SheafOfModules.unit _) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerRight (presheafComparison hπ ho d hn) asGroups)

include hπ ho hn in
/-- Every principal open in every affine chart is acyclic for the model
sheaf, in every positive degree. -/
theorem acyclic_chart (a : C d) (q : ℕ) :
    Subsingleton ((additiveSheaf n i).H' (q+1) (chartOpen d a)) := by
  let A := CommRingCat.of (Thick n d)
  let U := PrimeSpectrum.basicOpen (reduceChart n d a)
  have h := affine_acyclic A (reduceChart n d a) q
  rw [← thickOpen_basic hπ ho d hn a]
  let e := rangeCohomology' (thickChart_open hπ ho d hn) (additiveSheaf n i) (q+1) U ≪≫
    (CategoryTheory.Sheaf.cohomologyPresheafFunctor _ (q+1) ⋙
      (CategoryTheory.evaluation _ AddCommGrpCat).obj (op U)).mapIso (additiveComparison hπ ho d hn)
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h

end ScottishThirtyNine.Charts.Center.Fibre
end
