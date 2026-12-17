module
public import LocalPerfectoid.Questions.Q25.PathCone
public import LocalPerfectoid.Questions.Q25.AtlasCriterion

/-! # Pullbacks along actual morphisms of the affinoid return tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishTwentyOne.Tilde Model

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    [CompleteSpace A] (P : PairOfDefinition A)
    (hs : IsSheafyForEveryPresentation (powerBoundedSubring A))
    (f : A →+* A) (hc : Continuous f) {Y : PreAdicSpace.{0}}

abbrev fullPair (A : Type) [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A] : Pair A :=
  ⟨powerBoundedSubring A, isRingOfIntegralElements_powerBoundedSubring A⟩

abbrev chart := presentationLimitPreAdicSpace P (powerBoundedSubring A)
  (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem P.le_powerBoundedSubring

abbrev returnHom : Pair.Hom (fullPair A) (fullPair A) :=
  ⟨f, hc, plus hc⟩

abbrev dynamics : chart P ⟶ chart P :=
  presentationLimitPreAdicSpacePairComap P P P.le_powerBoundedSubring P.le_powerBoundedSubring
    (hs.isSheaf P P.le_powerBoundedSubring) (returnHom f hc)

variable (T : PathCone (dynamics P hs f hc) Y)

omit [CompleteSpace A] in
theorem dynamics_base :
    (fun y : Space A ↦ ((dynamics P hs f hc).base y : Space A)) = pull f hc := by
  rw [dynamics, presentationLimitPreAdicSpacePairComap_base]
  rfl

omit [CompleteSpace A] in
theorem point_paths :
    ∃ E : Y ≃ₜ Isometric.compatible f, ∀ y i, (E y).val i = (T.level i).base y := by
  have h : Paths (fun y : Space A ↦ ((dynamics P hs f hc).base y : Space A)) =
      Isometric.compatible f := by rw [dynamics_base, affinoid_paths]
  exact ⟨T.points.trans (Homeomorph.setCongr h), T.at_level⟩

abbrev scalars (n : ℕ) : A →+* SpaceSections Y :=
  presentationLimitAppTop P (powerBoundedSubring A)
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring (T.level n)

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : presentationLimitPreAdicSpace Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ Y)

abbrev onChart (i : ℕ) : Pair.Hom (fullPair A) S :=
  presentationLimitHomPairHom P Q (fullPair A) S P.le_powerBoundedSubring hQ
    (w ≫ T.level i)

include hS in
private theorem comap_eq (i : ℕ) :
    presentationLimitPreAdicSpacePairComap P Q P.le_powerBoundedSubring hQ
      (hS.isSheaf Q hQ) (onChart P hs f hc T S Q hQ w i) = w ≫ T.level i :=
  presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom P Q _ _
    P.le_powerBoundedSubring hQ (hS.isSheaf Q hQ) _

local notation "v" => onChart P hs f hc T S Q hQ w

include hS in
theorem chart_compat (i : ℕ) (a : A) :
    (v (i + 1)).toRingHom (f a) = (v i).toRingHom a := by
  have h : (v (i + 1)).comp (returnHom f hc) = v i := by
    let ψ := presentationLimitPreAdicSpaceHomEquiv P Q (fullPair A) S
      P.le_powerBoundedSubring hQ (hS.isSheaf Q hQ)
    apply ψ.symm.injective
    unfold ψ
    rw [presentationLimitPreAdicSpaceHomEquiv_symm_apply,
      presentationLimitPreAdicSpaceHomEquiv_symm_apply,
      presentationLimitPreAdicSpacePairComap_comp P P Q P.le_powerBoundedSubring
      P.le_powerBoundedSubring hQ (hs.isSheaf P P.le_powerBoundedSubring),
      comap_eq P hs f hc T S hS Q hQ w, comap_eq P hs f hc T S hS Q hQ w, Category.assoc]
    exact congrArg (fun u ↦ w ≫ u) (T.compat i)
  have h' := congrArg Pair.Hom.toRingHom h
  rw [Pair.Hom.toRingHom_comp] at h'
  exact RingHom.congr_fun h' a

include hS in
theorem chart_point (i : ℕ) (x : spa S.plus) :
    ((T.level i).base (w.base x) : Space A).val =
      ValuationSpectrum.comap (v i).toRingHom x.val := by
  change ((w ≫ T.level i).base x : Space A).val = _
  rw [← comap_eq P hs f hc T S hS Q hQ w i,
    presentationLimitPreAdicSpacePairComap_base]
  exact spaComap_val _ _ _ _ _ _

include hS in
theorem chart_sections (i : ℕ) (z : A) :
    w.appTop (scalars P hs f hc T i z) = (presentationLimitPreAdicSpaceTopIso Q S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).inv.val ((v i).toRingHom z) := by
  unfold scalars
  rw [← RingHom.comp_apply, ← presentationLimitAppTop_comp, ← comap_eq P hs f hc T S hS Q hQ w i]
  exact RingHom.congr_fun (presentationLimitAppTop_pairComap P Q (fullPair A) S
    P.le_powerBoundedSubring hQ (hS.isSheaf Q hQ) (v i)) z

end ScottishTwentyFive.Eventual.Rigid
end
