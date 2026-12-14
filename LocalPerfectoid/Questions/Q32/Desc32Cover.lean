module
public import LocalPerfectoid.Questions.Q32.Desc32Base
import TauCeti.Topology.Algebra.OpenMapping.Complete

/-!
# Surjectivity of the Laurent differential without noetherian hypotheses

Algebraic Laurent polynomials split into positive and negative parts without
enlarging the adic neighbourhoods. Consequently the difference of the two
restrictions has an open image after completion. The image is also dense.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open TauCeti.Huber.PairOfDefinition Topology UniformSpace
open SplitNil
attribute [local instance] Classical.decEq

def overlap {C : Type} [CommRing C] (x : C) : RationalChart C :=
  ⟨1*x, {x*x,x,1},(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))⟩

def diff {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (u : X →+* Z) (v : Y →+* Z) : X × Y →+ Z :=
  u.toAddMonoidHom.comp (AddMonoidHom.fst X Y) -
    v.toAddMonoidHom.comp (AddMonoidHom.snd X Y)

theorem diff_apply {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (u : X →+* Z) (v : Y →+* Z) (p : X × Y) :
    diff u v p = u p.1 - v p.2 := rfl

section
variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
  [CompleteSpace C] [T2Space C] [IsTopologicalRing C] [IsTateRing C] [IsUniform C]

set_option maxHeartbeats 1000000 in
theorem laurentAux (P : PairOfDefinition C) (x : C)
    (S : Type) [CommRing S] [Algebra C S] [IsLocalization.Away (1 : C) S]
    (R : Type) [CommRing R] [Algebra C R] [IsLocalization.Away x R]
    (W : Type) [CommRing W] [Algebra C W] [IsLocalization.Away (1*x) W]
    (h₁ : HasDenominatorPower P ({x,1} : Finset C) 1 S)
    (h₂ : HasDenominatorPower P ({1} : Finset C) x R)
    (h₃ : HasDenominatorPower P ({x*x,x,1} : Finset C) (1*x) W) :
    letI := locUniformSpace P ({x,1} : Finset C) 1 S h₁
    letI := isUniformAddGroup_locUniformSpace P ({x,1} : Finset C) 1 S h₁
    letI := isTopologicalRing_locUniformSpace P ({x,1} : Finset C) 1 S h₁
    letI := locUniformSpace P ({1} : Finset C) x R h₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset C) x R h₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset C) x R h₂
    letI := locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
    letI := isUniformAddGroup_locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
    letI := isTopologicalRing_locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
    ∃ (u : Completion S →+* Completion W) (v : Completion R →+* Completion W),
      u.comp (toCompletionLoc P ({x,1} : Finset C) 1 S h₁) =
        toCompletionLoc P ({x*x,x,1} : Finset C) (1*x) W h₃ ∧
      v.comp (toCompletionLoc P ({1} : Finset C) x R h₂) =
        toCompletionLoc P ({x*x,x,1} : Finset C) (1*x) W h₃ ∧
      Continuous (diff u v) ∧
      Function.Exact ((toCompletionLoc P ({x,1} : Finset C) 1 S h₁).prod
        (toCompletionLoc P ({1} : Finset C) x R h₂)) (diff u v) ∧
      Function.Surjective (diff u v) := by
  let _ := locUniformSpace P ({x,1} : Finset C) 1 S h₁
  have _ := isUniformAddGroup_locUniformSpace P ({x,1} : Finset C) 1 S h₁
  have _ := isTopologicalRing_locUniformSpace P ({x,1} : Finset C) 1 S h₁
  have _ := isHuberRing_completion_locTopology P ({x,1} : Finset C) 1 S h₁
  let _ := locUniformSpace P ({1} : Finset C) x R h₂
  have _ := isUniformAddGroup_locUniformSpace P ({1} : Finset C) x R h₂
  have _ := isTopologicalRing_locUniformSpace P ({1} : Finset C) x R h₂
  have _ := isHuberRing_completion_locTopology P ({1} : Finset C) x R h₂
  let _ := locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
  have _ := isUniformAddGroup_locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
  have _ := isTopologicalRing_locUniformSpace P ({x*x,x,1} : Finset C) (1*x) W h₃
  have _ := isHuberRing_completion_locTopology P ({x*x,x,1} : Finset C) (1*x) W h₃
  let u := restrictionRingHom P ({x,1} : Finset C) 1 S h₁ ({x*x,x,1} : Finset C)
    (1*x) W h₃ x rfl (by simp)
  let v := restrictionRingHom P ({1} : Finset C) x R h₂ ({x*x,x,1} : Finset C)
    (1*x) W h₃ 1 (mul_comm 1 x) (by simp)
  have hu : Continuous u := continuous_restrictionRingHom ..
  have hv : Continuous v := continuous_restrictionRingHom ..
  have hc : Continuous (diff u v) := (hu.comp continuous_fst).sub (hv.comp continuous_snd)
  refine ⟨u,v,restrictionRingHom_comp_toCompletionLoc ..,restrictionRingHom_comp_toCompletionLoc ..,
    hc, laurentCover_exact_of_isUniform P x S R h₂ W, ?_⟩
  have ho : IsOpenMap (diff u v) := by
    apply isOpenMap_of_closure_image_mem_nhds _ hc.continuousAt
    intro U hU
    obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨m,_,hm⟩ := (localizationUniform P ({x,1} : Finset C) 1 S h₁
      ).hasBasis_nhds_zero_completion.mem_iff.mp ha
    obtain ⟨n,_,hn⟩ := (localizationUniform P ({1} : Finset C) x R h₂
      ).hasBasis_nhds_zero_completion.mem_iff.mp hb
    refine (localizationUniform P ({x*x,x,1} : Finset C) (1*x) W h₃
      ).hasBasis_nhds_zero_completion.mem_iff.mpr ⟨max m n, trivial, ?_⟩
    rw [coe_completionIdealImage, localizationUniform_idealImage]
    apply closure_mono
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p,hp,q,hq,e⟩ := exists_eq_add_of_mem_locIdealImage P x S R W _ hw
    refine ⟨((algebraMap C S p : S),-(q : Completion R)),hab ⟨hm ?_,hn ?_⟩,?_⟩
    · exact completionIdealImage_anti _ (le_max_left m n) (coe_mem_completionIdealImage _
        (by rw [localizationUniform_idealImage]; exact hp))
    · exact neg_mem (completionIdealImage_anti _ (le_max_right m n) (coe_mem_completionIdealImage _
        (by rw [localizationUniform_idealImage]; exact hq)))
    · simp only [diff_apply, u, v, restrictionRingHom_coe, IsLocalization.Away.lift_eq,
        map_neg, sub_neg_eq_add, e, Completion.coe_add]
  have hcl : IsClosed ((diff u v).range : Set (Completion W)) :=
    (diff u v).range.isClosed_of_isOpen (by
      change IsOpen (Set.range (diff u v))
      simpa using ho _ isOpen_univ)
  intro z
  refine closure_minimal ?_ hcl (Completion.denseRange_coe z)
  rintro _ ⟨w, rfl⟩
  let j : R →+* W := IsLocalization.Away.lift x
    (IsLocalization.Away.isUnit_of_dvd (1*x) ⟨1,mul_comm 1 x⟩)
  have : IsLocalization.Away x W := .of_associated (.of_eq (one_mul x))
  have hj : Function.Bijective j := IsLocalization.bijective (.powers x) j
    (IsLocalization.Away.lift_comp x _)
  obtain ⟨q,rfl⟩ := hj.surjective w
  refine ⟨(0,-(q : Completion R)), ?_⟩
  simp [diff_apply, v, j]

set_option maxHeartbeats 1000000 in
theorem laurent (P : PairOfDefinition C) (x : C) :
    ∃ (u : (pos x).model P →+* (overlap x).model P)
      (v : (neg x).model P →+* (overlap x).model P),
      u.comp ((pos x).ι P) = (overlap x).ι P ∧ v.comp ((neg x).ι P) = (overlap x).ι P ∧
      Continuous (diff u v) ∧ Function.Exact (((pos x).ι P).prod ((neg x).ι P)) (diff u v) ∧
      Function.Surjective (diff u v) := by
  have hp : HasDenominatorPower P ({x,1} : Finset C) 1 (Localization.Away (1 : C)) := (pos x).hden P
  have hn : HasDenominatorPower P ({1} : Finset C) x (Localization.Away x) := (neg x).hden P
  have hw : HasDenominatorPower P ({x*x,x,1} : Finset C) (1*x) (Localization.Away (1*x)) :=
    (overlap x).hden P
  exact laurentAux P x (Localization.Away (1 : C)) (Localization.Away x)
    (Localization.Away (1*x)) hp hn hw

end
end LocalPerfectoid.ScottishBook.Desc32
