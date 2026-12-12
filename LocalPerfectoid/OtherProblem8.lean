module

public import LocalPerfectoid.OtherStandard
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Localization
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.RingOfDefinition

/-!
# Scottish Book 8

Both sheafiness and uniformity of all rational sections are independent
of the subring of integral elements of an arbitrary Huber ring.

For sheafiness we localize at a rational open and pass to a standard
refinement there. The closed-form diagram for the standard refinement
is independent of the integral elements. Working with all represented
functors retains the topology on rings of sections.
-/

@[expose] public section
namespace LocalPerfectoid.IntegralChoice
noncomputable section
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Opposite
universe v
set_option maxHeartbeats 750000

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] {D B : Subring A}

lemma rational_cover (P : PairOfDefinition A) (hd : P.ringOfDefinition ≤ D)
    (hb : P.ringOfDefinition ≤ B) (hs : IsSheafyForEveryPresentation D)
    (h : IsRingOfIntegralElements B)
    {W : Opens ↥(spa B)} {ι : Type v} {U : ι → Opens ↥(spa B)}
    (hW : W ∈ spaRationalOpens B) (hU : ∀ i, U i ∈ spaRationalOpens B)
    (hcov : ⨆ i, U i = W)
    (E : TauCeti.TopCommRingCat.isCompleteSeparated.{v}.FullSubcategory) :
    (Presieve.ofArrows U fun i => homOfLE ((le_iSup U i).trans_eq hcov)).IsSheafFor
      (presentationLimitPresheaf P B ⋙ coyoneda.obj (op E)) := by
  obtain ⟨T,s,hT,rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  let hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT
  let _ := P.locUniformSpace T s _ hden
  have _ := P.isUniformAddGroup_locUniformSpace T s _ hden
  have _ := P.isTopologicalRing_locUniformSpace T s _ hden
  have _ := P.isHuberRing_completion_locTopology T s _ hden
  let Q := P.completionLocalization T s _ hden
  let R : Pair A := ⟨D,hs.isRingOfIntegralElements⟩
  have hs' := isSheafyForEveryPresentation_rationalLocalizationPair P R hd T s _ hden hT hs
  have hsh := ((isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf Q).mp hs').2 E
  have hB := h.isPowerBounded_of_mem
  have hB' := isRingOfIntegralElements_completedPlusSubring P B (fun j _ => hb j.property)
    hB T s _ hden
  obtain ⟨σ,hn⟩ := exists_iso_presentationLimitPresheaf_locOpensComap P B T s _ hden hB hT
  have hl (i : ι) : U i ≤ spaBasicOpen B T s := (le_iSup U i).trans_eq hcov
  have hv (i : ι) : locOpensComap P B T s _ hden (U i) ∈ spaRationalOpens
      (completedPlusSubring P B T s _ hden) :=
    locOpensComap_mem_spaRationalOpens P B T s _ hden (hU i)
  have hc : ⨆ i, locOpensComap P B T s _ hden (U i) =
      locOpensComap P B T s _ hden (spaBasicOpen B T s) := by
    rw [← hcov]
    exact SetLike.ext fun v => by simp [Opens.mem_iSup]
  have ht := top_cover (coyoneda.obj (op E)) hs'.isRingOfIntegralElements hB' hsh
    (locOpensComap_spaBasicOpen_self P B T s _ hden) hv hc
  refine (TauCeti.TopologicalSpace.Opens.isSheafFor_ofArrows_iff_of_equiv
    (F := presentationLimitPresheaf P B ⋙ coyoneda.obj (op E))
    (G := presentationLimitPresheaf Q (completedPlusSubring P B T s _ hden) ⋙ coyoneda.obj (op E))
    (locOpensComap P B T s _ hden) (fun _ _ h => locOpensComap_mono P B T s _ hden h)
    (locOpensComap_inf P B T s _ hden) (fun V hV V' hV' => inf_mem_spaRationalOpens hV hV')
    hW hU hl (fun V hV hVW => ((coyoneda.obj (op E)).mapIso (σ V hV hVW)).toEquiv)
    ?_).2 ht
  intro V V' hV hV' hVW hle x
  simp only [Iso.toEquiv_fun, Functor.mapIso_hom, Functor.comp_map]
  dsimp [coyoneda]
  rw [Category.assoc,Category.assoc,hn hV hV' hVW hle]

theorem transfer (h : IsRingOfIntegralElements B) (hs : IsSheafyForEveryPresentation D) :
    IsSheafyForEveryPresentation B := by
  obtain ⟨P,hP⟩ := exists_pairOfDefinition_ringOfDefinition_le (C := D ⊓ B)
    (by rw [Subring.coe_inf]; exact hs.isRingOfIntegralElements.isOpen.inter h.isOpen)
  refine (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr
    ⟨h, isSheaf_presentationLimitPresheaf_of_isSheaf_rational ?_⟩
  intro E
  exact isSheaf_rational_comp_of_isSheafFor_ofArrows P (coyoneda.obj (op E))
    fun hW hU hcov => rational_cover P (hP.trans inf_le_left) (hP.trans inf_le_right)
      hs h hW hU hcov E

/-- **Problem 8, sheafiness**, without a Tate or completeness hypothesis. -/
theorem problem8_sheafy (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B) :
    IsSheafyForEveryPresentation D ↔ IsSheafyForEveryPresentation B :=
  ⟨transfer hB,transfer hD⟩

/-- Stable uniformity read directly on the rational sections of the
presheaf of this particular pair. -/
def RationalSectionsUniform (P : PairOfDefinition A) (B : Subring A) : Prop :=
  ∀ W ∈ spaRationalOpens B, IsUniform ((presentationLimitPresheaf P B).obj (op W))

theorem uniform_iff (P : PairOfDefinition A) (h : IsRingOfIntegralElements B) :
    RationalSectionsUniform P B ↔
      ∀ (T : Finset A) (s : A) (ho : IsOpen (Ideal.span (T : Set A) : Set A)),
        IsUniform (rep P ho s).completionLocObj := by
  have he (T : Finset A) (s : A) (ho : IsOpen (Ideal.span (T : Set A) : Set A)) :
      IsUniform ((presentationLimitPresheaf P B).obj (op (spaBasicOpen B T s))) ↔
      IsUniform (rep P ho s).completionLocObj :=
    (TauCeti.TopCommRingCat.isCompleteSeparated.ι.mapIso
      (iso h.isPowerBounded_of_mem (rep P ho s) ho rfl)).isUniform_iff
  refine ⟨fun hb T s ho => (he T s ho).mp (hb _ (spaBasicOpen_mem_spaRationalOpens ho)),
    fun hb W hW => ?_⟩
  obtain ⟨T,s,hT,rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  exact (he T s hT).mpr (hb T s hT)

/-- **Problem 8, stable uniformity.** The two presheaves and their two
choices of pair of definition are allowed to be different. -/
theorem problem8_stablyUniform (P Q : PairOfDefinition A)
    (hD : IsRingOfIntegralElements D) (hB : IsRingOfIntegralElements B) :
    RationalSectionsUniform P D ↔ RationalSectionsUniform Q B := by
  rw [uniform_iff P hD,uniform_iff Q hB]
  refine forall_congr' fun T => forall_congr' fun s => forall_congr' fun ho => ?_
  change IsUniform (P.completionLocObj T s (Localization.Away s)
    (P.hasDenominatorPower_of_isOpen_span T s _ ho)) ↔
      IsUniform (Q.completionLocObj T s (Localization.Away s)
        (Q.hasDenominatorPower_of_isOpen_span T s _ ho))
  rw [P.completionLocObj_congr_pairOfDefinition Q _ _ _ _]

/-- For Tate rings the section-based formulation agrees with Tau Ceti's
intrinsic stable uniformity. -/
theorem uniform_iff_intrinsic {R : Type v} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] (P : PairOfDefinition R) {B : Subring R}
    (hB : IsRingOfIntegralElements B) :
    RationalSectionsUniform P B ↔ IsStablyUniform R :=
  (uniform_iff P hB).trans (isStablyUniform_iff_forall_isUniform_completionLocObj P).symm

end
end LocalPerfectoid.IntegralChoice
