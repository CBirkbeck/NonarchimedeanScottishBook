module
public import LocalPerfectoid.Questions.Q25.GlueFinite
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.LaurentCover.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.StronglyNoetherian
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Flat

/-! # Finite module gluing on the completed Laurent localizations -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum ScottishThirty.Patching
open ScottishNine.Laurent UniformSpace TauCeti.Huber.PairOfDefinition
attribute [local instance] Classical.decEq
set_option maxHeartbeats 2200000

section
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- The two comparison maps recover every finite patching datum
from the finite module of compatible pairs. -/
def Effective (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D) : Prop :=
  letI := l.toAlgebra
  letI := r.toAlgebra
  letI := p.toAlgebra
  letI := q.toAlgebra
  letI := (p.comp l).toAlgebra
  ∃ (_ : IsScalarTower A B D) (_ : IsScalarTower A C D),
    ∀ Z : PatchingData A B C D, Module.Finite B Z.left → Module.Finite C Z.right →
      Module.Finite A Z.sections ∧ Function.Bijective Z.compareLeft ∧
        Function.Bijective Z.compareRight

theorem effective [IsNoetherianRing B]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B]
    [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [T2Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (H : StrictCut l r p q) (hd : DenseRange q) (hp : p.Flat) (hq : q.Flat) :
    Effective l r p q := by
  let := l.toAlgebra
  let := r.toAlgebra
  let := p.toAlgebra
  let := q.toAlgebra
  let := (p.comp l).toAlgebra
  have tl : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have tr : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq H.comm
  have : Module.Flat B D := hp
  have : Module.Flat C D := hq
  exact ⟨tl,tr,fun Z _ _ ↦ glue_finite (A := A) (B := B) (C := C) (D := D) H hd Z⟩

end

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsTateRing A] [IsStronglyNoetherian A]
    (P : PairOfDefinition A) (f : A)
    (S₁ : Type) [CommRing S₁] [Algebra A S₁] [IsLocalization.Away (1 : A) S₁]
    (S₂ : Type) [CommRing S₂] [Algebra A S₂] [IsLocalization.Away f S₂]
    (S₁₂ : Type) [CommRing S₁₂] [Algebra A S₁₂] [IsLocalization.Away (1 * f) S₁₂]

local notation "L" => (insert f {1} : Finset A)
local notation "M" => ({1} : Finset A)
local notation "O" => ({f * f, f, 1} : Finset A)
local notation "v" => (IsLocalization.Away.lift f
  (IsLocalization.Away.isUnit_of_dvd (1 * f) (Exists.intro 1 (mul_comm 1 f))) : S₂ →+* S₁₂)

/-- Effective descent of arbitrary finite modules across a Laurent cover
of a complete Hausdorff strongly noetherian Tate ring. -/
theorem laurent (h₁ : HasDenominatorPower P L 1 S₁)
    (h₂ : HasDenominatorPower P M f S₂)
    (h₁₂ : HasDenominatorPower P O (1*f) S₁₂) :
    letI := locUniformSpace P L 1 S₁ h₁
    letI := isUniformAddGroup_locUniformSpace P L 1 S₁ h₁
    letI := isTopologicalRing_locUniformSpace P L 1 S₁ h₁
    letI := locUniformSpace P M f S₂ h₂
    letI := isUniformAddGroup_locUniformSpace P M f S₂ h₂
    letI := isTopologicalRing_locUniformSpace P M f S₂ h₂
    letI := locUniformSpace P O (1*f) S₁₂ h₁₂
    letI := isUniformAddGroup_locUniformSpace P O (1*f) S₁₂ h₁₂
    letI := isTopologicalRing_locUniformSpace P O (1*f) S₁₂ h₁₂
    Effective
      (P.toCompletionLoc L 1 S₁ h₁)
      (P.toCompletionLoc M f S₂ h₂)
      (P.restrictionRingHom L 1 S₁ h₁ O (1*f) S₁₂ h₁₂ f rfl (by simp))
      (P.restrictionRingHom M f S₂ h₂ O (1*f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp)) := by
  let _ := P.locUniformSpace L 1 S₁ h₁
  have _ := P.isUniformAddGroup_locUniformSpace L 1 S₁ h₁
  have _ := P.isTopologicalRing_locUniformSpace L 1 S₁ h₁
  have _ := P.isTateRing_completion_locTopology_of_isTateRing L 1 S₁ h₁
  let _ := P.locUniformSpace M f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace M f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace M f S₂ h₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing M f S₂ h₂
  let _ := P.locUniformSpace O (1*f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace O (1*f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace O (1*f) S₁₂ h₁₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing O (1*f) S₁₂ h₁₂
  have _ := P.isStronglyNoetherian_completion L 1 S₁ h₁ (by exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one)
  have : IsNoetherianRing (Completion S₁) := isNoetherianRing_of_isStronglyNoetherian
    (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
  let l := P.toCompletionLoc L 1 S₁ h₁
  let r := P.toCompletionLoc M f S₂ h₂
  let p := P.restrictionRingHom L 1 S₁ h₁ O (1*f) S₁₂ h₁₂ f rfl (by simp)
  let q := P.restrictionRingHom M f S₂ h₂ O (1*f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp)
  have hd : DenseRange q := by
    have : IsLocalization.Away f S₁₂ := by
      simpa only [one_mul] using (inferInstance : IsLocalization.Away (1 * f) S₁₂)
    let e := IsLocalization.algEquiv (Submonoid.powers f) S₂ S₁₂
    have h : v = e.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext a
      exact (IsLocalization.Away.lift_eq f (IsLocalization.Away.isUnit_of_dvd
        (S := S₁₂) (1 * f) ⟨1, mul_comm 1 f⟩) a).trans (e.commutes a).symm
    intro z
    refine closure_mono ?_ (Completion.denseRange_coe z)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    refine ⟨↑y,?_⟩
    unfold q
    rw [restrictionRingHom_coe,h]
    rfl
  have hex : Function.Exact (l.prod r) (delta p q) :=
    laurentCover_exact P f S₁ S₂ S₁₂ h₂
  have cut : Cut l r p q := by
    constructor
    · intro x
      exact sub_eq_zero.mp ((hex (l x,r x)).mpr ⟨x,rfl⟩)
    · intro x y hx hy
      exact laurentCover_injective P f S₁ S₂ h₂ (Prod.ext hx hy)
    · intro x y h
      obtain ⟨a,ha⟩ := (hex (x,y)).mp (sub_eq_zero.mpr h)
      exact ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
    · intro z
      obtain ⟨w,hw⟩ := laurentCover_surjective P f S₁ S₂ S₁₂ h₂ z
      exact ⟨w.1,w.2,hw⟩
  have H : StrictCut l r p q := strict_of_complete cut
    (P.continuous_toCompletionLoc L 1 S₁ h₁)
    (P.continuous_toCompletionLoc M f S₂ h₂)
    (P.continuous_restrictionRingHom L 1 S₁ h₁ O (1*f) S₁₂ h₁₂ f rfl (by simp))
    (P.continuous_restrictionRingHom M f S₂ h₂ O (1*f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp))
  exact effective H hd
    (P.flat_restrictionRingHom L 1 S₁ h₁ O (1*f) S₁₂ h₁₂ f rfl (by simp) (by exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one))
    (P.flat_restrictionRingHom M f S₂ h₂ O (1*f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp) (by exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one))

end ScottishTwentyFive.Eventual.Descent
end
