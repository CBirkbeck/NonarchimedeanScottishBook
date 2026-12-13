/-
Adapted from Tau Ceti's LaurentCover.Basic, Apache-2.0. See LICENSE-TauCeti.
-/
module
public import LocalPerfectoid.NilSheafyExact
public import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Surjective

/-! # Problem 19. Surjectivity on the Laurent overlap

We do not need strong noetherianity, uniformity, the Tate hypothesis or
sheafiness for this step. Before completion, the restriction from the
negative chart to the overlap is bijective on underlying rings. The
difference map is open by splitting each basic neighbourhood. Consequently
its map on separated completions is surjective.
-/

@[expose] public section
noncomputable section
open Topology TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization
open UniformSpace LocalPerfectoid.ScottishBook
namespace ScottishNineteen
attribute [local instance] Classical.decEq

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (f : A)
  (S₁ : Type*) [CommRing S₁] [Algebra A S₁] [IsLocalization.Away (1 : A) S₁]
  (S₂ : Type*) [CommRing S₂] [Algebra A S₂] [IsLocalization.Away f S₂]
  (S₁₂ : Type*) [CommRing S₁₂] [Algebra A S₁₂] [IsLocalization.Away (1 * f) S₁₂]
  (hden₂ : HasDenominatorPower P ({1} : Finset A) f S₂)

theorem laurent_surjective :
    letI hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
    letI hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
      ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
      (by simp) (by simp) hden₁ hden₂
    letI := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    Function.Surjective
      ((restrictionRingHom P ({f, 1} : Finset A) 1 S₁ hden₁ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ f rfl
          (by simp)).toAddMonoidHom.comp
          (AddMonoidHom.fst (UniformSpace.Completion S₁) (UniformSpace.Completion S₂)) -
        (restrictionRingHom P ({1} : Finset A) f S₂ hden₂ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ 1 (mul_comm 1 f)
          (by simp)).toAddMonoidHom.comp
          (AddMonoidHom.snd (UniformSpace.Completion S₁) (UniformSpace.Completion S₂))) := by
  have hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
  have hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
    ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
    (by simp) (by simp) hden₁ hden₂
  let _ := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  let _ := locUniformSpace P ({1} : Finset A) f S₂ hden₂
  let _ := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  have _ := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  have _ := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  let U := ({f, 1} : Finset A)
  let V := ({1} : Finset A)
  let W := ({f*f, f, 1} : Finset A)
  have topu := locUniformSpace_toTopologicalSpace P U 1 S₁ hden₁
  have basisu := hasBasis_nhds_zero_locTopology P U 1 S₁ hden₁
  rw [← topu] at basisu
  have topv := locUniformSpace_toTopologicalSpace P V f S₂ hden₂
  have basisv := hasBasis_nhds_zero_locTopology P V f S₂ hden₂
  rw [← topv] at basisv
  have topw := locUniformSpace_toTopologicalSpace P W (1*f) S₁₂ hden₁₂
  have basisw := hasBasis_nhds_zero_locTopology P W (1*f) S₁₂ hden₁₂
  rw [← topw] at basisw
  let r : S₁ →+* S₁₂ := IsLocalization.Away.lift 1
    (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨f,rfl⟩)
  let s : S₂ →+* S₁₂ := IsLocalization.Away.lift f
    (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1,mul_comm 1 f⟩)
  have hr : Continuous r := by
    rw [topu,topw]
    exact continuous_awayLift_locTopology P U 1 S₁ hden₁ W (1*f) S₁₂ hden₁₂ f rfl (by simp [U,W])
  have hs : Continuous s := by
    rw [topv,topw]
    exact continuous_awayLift_locTopology P V f S₂ hden₂ W (1*f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp [V,W])
  let d := r.toAddMonoidHom.comp (AddMonoidHom.fst S₁ S₂) -
    s.toAddMonoidHom.comp (AddMonoidHom.snd S₁ S₂)
  have hd : Continuous d := (hr.comp continuous_fst).sub (hs.comp continuous_snd)
  have hsur : Function.Surjective d := by
    have : IsLocalization.Away f S₁₂ := .of_associated (.of_eq (one_mul f))
    intro x
    obtain ⟨b,hb⟩ := (IsLocalization.bijective (.powers f) s
      (IsLocalization.Away.lift_comp f _)).surjective (-x)
    exact ⟨(0,b), show r 0 - s b = x by rw [map_zero,hb,zero_sub,neg_neg]⟩
  have ho : IsOpenMap d := by
    rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero,Filter.le_map_iff]
    intro T hT
    rw [nhds_prod_eq] at hT
    obtain ⟨B,hB,C,hC,hBC⟩ := Filter.mem_prod_iff.mp hT
    obtain ⟨m,_,hm⟩ := basisu.mem_iff.mp hB
    obtain ⟨n,_,hn⟩ := basisv.mem_iff.mp hC
    refine Filter.mem_of_superset (basisw.mem_of_mem
      (i := max m n) trivial) (fun x hx ↦ ?_)
    obtain ⟨a,ha,b,hb,he⟩ := exists_eq_add_of_mem_locIdealImage P f S₁ S₂ S₁₂ (max m n) hx
    refine ⟨(algebraMap A S₁ a,-b),hBC ⟨hm (locIdealImage_antitone P U 1 S₁
      (le_max_left m n) ha),hn (locIdealImage_antitone P V f S₂ (le_max_right m n)
        (neg_mem hb))⟩,?_⟩
    change r (algebraMap A S₁ a) - s (-b) = x
    rw [map_neg,sub_neg_eq_add,he]
    exact congrArg (· + s b) (IsLocalization.Away.lift_eq _ _ _)
  have : NonarchimedeanRing S₁ := by rw [topu]; exact nonarchimedeanRing_locTopology P U 1 S₁ hden₁
  have : NonarchimedeanRing S₂ := by rw [topv]; exact nonarchimedeanRing_locTopology P V f S₂ hden₂
  have : (𝓝 (0:S₁)).IsCountablyGenerated :=
    basisu.isCountablyGenerated
  have : (𝓝 (0:S₂)).IsCountablyGenerated :=
    basisv.isCountablyGenerated
  have : (𝓝 (0:S₁ × S₂)).IsCountablyGenerated := by rw [nhds_prod_eq]; infer_instance
  let F := (AddMonoidHom.fst S₁ S₂).completion continuous_fst
  let G := (AddMonoidHom.snd S₁ S₂).completion continuous_snd
  let R := restrictionRingHom P U 1 S₁ hden₁ W (1*f) S₁₂ hden₁₂ f rfl (by simp [U,W])
  let Q := restrictionRingHom P V f S₂ hden₂ W (1*f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp [V,W])
  have hR : Continuous R :=
    continuous_restrictionRingHom P U 1 S₁ hden₁ W (1*f) S₁₂ hden₁₂ f rfl _
  have hQ : Continuous Q :=
    continuous_restrictionRingHom P V f S₂ hden₂ W (1*f) S₁₂ hden₁₂ 1 (mul_comm 1 f) _
  intro y
  obtain ⟨z, rfl⟩ := d.surjective_completion hd hsur ho y
  refine ⟨(F z,G z),?_⟩
  change R (F z) - Q (G z) = d.completion hd z
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((hR.comp Completion.continuous_map).sub (hQ.comp Completion.continuous_map))
      Completion.continuous_map
  | ih z =>
    unfold F G R Q
    erw [AddMonoidHom.completion_coe,AddMonoidHom.completion_coe, AddMonoidHom.completion_coe,
      restrictionRingHom_coe,restrictionRingHom_coe,← Completion.coe_sub]
    rfl

end ScottishNineteen
