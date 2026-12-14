module

public import LocalPerfectoid.Shared.AdicFibreAtlas
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform

/-!
# Uniformity on all opens of a stably uniform affinoid

Apply the topological sheaf condition to a cover by rational opens.
Boundedness is checked using the product of the neighbourhood filter at
zero with the principal filter of the power-bounded elements.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace CategoryTheory TopologicalSpace Opposite Filter Topology Pointwise
set_option maxHeartbeats 1500000

theorem uniform_of_inducing {R ι : Type} [CommRing R] [TopologicalSpace R]
    {E : ι → Type} [∀ i, CommRing (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalRing (E i)] {w : R} (hw : IsPseudoUniformizer w)
    (f : ∀ i, R →+* E i) (hc : ∀ i, Continuous (f i))
    (hi : IsInducing (fun x i => f i x)) (hE : ∀ i, IsUniform (E i)) : IsUniform R := by
  let S := {x : R | IsPowerBounded x}
  let l := 𝓝 (0 : R) ×ˢ 𝓟 S
  have h : Tendsto (fun x : R × R => x.1 * x.2) l (𝓝 0) := by
    refine hi.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun i => ?_)
    change Tendsto (fun x : R × R => f i (x.1 * x.2)) l (𝓝 (f i 0))
    simp only [map_zero, map_mul]
    refine (isUniform_iff.mp (hE i)).tendsto_mul (a := (fun x : R × R => f i x.1))
      (b := (fun x : R × R => f i x.2)) ?_ ?_
    · simpa only [map_zero, Function.comp_def] using
        ((hc i).tendsto 0).comp (show Tendsto Prod.fst l (𝓝 0) from tendsto_fst)
    · have hb : ∀ᶠ x : R × R in l, x.2 ∈ S := tendsto_snd (mem_principal.mpr Set.Subset.rfl)
      exact hb.mono fun _ hx => IsPowerBounded.map_of_isPseudoUniformizer hw
        (hc i).continuousAt hx
  refine isUniform_iff.mpr (isBounded_iff.mpr ?_)
  intro U hU
  obtain ⟨V,hV,T,hT,hVT⟩ := mem_prod_iff.mp (h hU)
  refine ⟨V,hV,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact hVT (show (x,y) ∈ V ×ˢ T from ⟨hx,mem_principal.mp hT hy⟩)

def UniformSections (X : PreAdicSpace.{0}) : Prop :=
  ∀ U : Opens X, IsUniform (X.toPresheafedSpace.presheaf.obj (op U)).obj

theorem uniform_sections_of_iso {X Y : PreAdicSpace.{0}}
    (e : X ≅ Y) (hY : UniformSections Y) : UniformSections X := by
  intro U
  let f := (PreAdicSpace.forgetToPresheafedSpace.mapIso e).inv
  let a := asIso (f.c.app (op U))
  exact (Iso.isUniform_iff (TopCommRingCat.isCompleteSeparated.ι.mapIso a)).mpr
    (hY ((Opens.map f.base).obj U))

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

theorem uniform_glue (P : PairOfDefinition A) {Aplus : Subring A}
    (h : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus))
    (W : Opens ↥(spa Aplus)) {ι : Type} (U : ι → Opens ↥(spa Aplus))
    (hUW : ∀ i, U i ≤ W) (hc : ∀ x ∈ W, ∃ i, x ∈ U i)
    (hU : ∀ i, IsUniform (presentationLimit (P := P) Aplus (U i))) :
    IsUniform (presentationLimit (P := P) Aplus W) := by
  let F := presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus)) F :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
  let f := fun i => homOfLE (hUW i)
  have hi := (isInducing_restrictionMap_iff_isInducing_presentationLimitMap P hUW).mp
    ((TopCommRingCat.isInducing_restrictionMap_ofArrows_iff F U f).mp
      (TopCommRingCat.isInducing_restrictionMap_of_isSheafFor F (Sieve.ofArrows U f).arrows
        (fun E => (hO E).isSheafFor _ (by
          rw [Sieve.generate_sieve]
          intro x hx
          obtain ⟨i, hi⟩ := hc x hx
          exact ⟨_, f i, Sieve.ofArrows_mk _ _ i, hi⟩))))
  obtain ⟨w, hw⟩ : ∃ w : (CompleteSeparatedTopCommRingCat.of A).obj, IsPseudoUniformizer w := by
    rw [CompleteSeparatedTopCommRingCat.of_obj]
    exact IsTateRing.exists_isPseudoUniformizer (A := A)
  exact uniform_of_inducing (hw.map (toPresentationLimit (P := P) Aplus W).hom.property)
    (fun i => (presentationLimitMap (P := P) (hUW i)).hom.val)
    (fun i => (presentationLimitMap (P := P) (hUW i)).hom.property) hi hU

theorem uniform_sections [hs : IsStablyUniform A]
    (S : Pair A) (h : IsSheafyForEveryPresentation S.plus) :
    UniformSections (ofPair S h).obj := by
  obtain ⟨P,hP,hsh⟩ := h.exists_compatible_isSheaf
  let e := PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation S h P hP)
  apply uniform_sections_of_iso e
  intro W
  change IsUniform ((presentationLimitPresheaf P S.plus).obj (op W)).obj
  rw [presentationLimitPresheaf_obj]
  let V : Opens ↥(spa S.plus) := W
  let U := fun i : PresentationIndex (P := P) S.plus V ↦ spaBasicOpen S.plus i.pres.num i.pres.den
  exact uniform_glue P hsh V U (fun i => i.le_open)
    (fun _ hx => exists_presentationIndex_mem (P := P) hx) (fun i =>
    (isStablyUniform_iff_forall_isUniform_presentationLimit P
      S.isRingOfIntegralElements.isPowerBounded_of_mem).mp hs (U i)
        (spaBasicOpen_mem_spaRationalOpens i.isOpen_span))

end
end LocalPerfectoid.Fibres
