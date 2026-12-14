module
public import LocalPerfectoid.Questions.Q32.Desc32Principal
public import Mathlib.RingTheory.Ideal.Oka
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.Huber.OpenMapping

/-!
# Reduction to prime coefficient ideals

The simultaneous conditions of closed image and injectivity after tensoring
form an Oka predicate. In a noetherian coefficient algebra it therefore
suffices to test them for prime ideals. Nilpotents in the final quotient
require no separate test.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open TensorProduct Topology

section Algebra
variable {T C : Type} [CommRing T] [CommRing C] [Algebra T C]

private theorem mem_map_iff (J : Ideal T) (y : C) :
    y ∈ J.map (algebraMap T C) ↔ ∃ u : J ⊗[T] C, (TensorProduct.lid T C) (J.subtype.rTensor C u) = y := by
  change _ ↔ y ∈ ((TensorProduct.lid T C).comp (J.subtype.rTensor C)).range
  rw [Ideal.subtype_rTensor_range, Ideal.smul_top_eq_map]
  rfl

set_option maxHeartbeats 800000 in
theorem tensor_colon (J : Ideal T) (a : T)
    (hs : Function.Injective ((J ⊔ Ideal.span {a}).subtype.rTensor C))
    (hc : Function.Injective ((J.colon (Ideal.span {a})).subtype.rTensor C)) :
    Function.Injective (J.subtype.rTensor C) ∧
    {y : C | y * algebraMap T C a ∈ J.map (algebraMap T C)} =
      ((J.colon (Ideal.span {a})).map (algebraMap T C) : Set C) := by
  let H := J ⊔ Ideal.span {a}
  let L := J.colon (Ideal.span {a})
  let f : L →ₗ[T] T × J := {
    toFun := fun x => (x,⟨-(x.val * a),J.neg_mem (Ideal.mem_colon_span_singleton.mp x.property)⟩)
    map_add' := by intros; ext <;> simp [add_mul,add_comm]
    map_smul' := by intros; ext <;> simp [mul_assoc] }
  let g : T × J →ₗ[T] H := {
    toFun := fun x => ⟨x.2.val + x.1 * a, Submodule.mem_sup.mpr
      ⟨_,x.2.property,_,Ideal.mem_span_singleton'.mpr ⟨x.1,rfl⟩,rfl⟩⟩
    map_add' := by intros; ext; simp [add_mul,add_add_add_comm]
    map_smul' := by intros; ext; simp [mul_add,mul_assoc] }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨y,hy,x,hx,e⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨(u,⟨y,hy⟩),Subtype.ext e⟩
  have he : Function.Exact f g := by
    rintro ⟨x,y⟩
    constructor
    · intro h
      have hy : y.val + x * a = 0 := congrArg Subtype.val h
      have e : y.val = -(x*a) := eq_neg_of_add_eq_zero_left hy
      have hx : x ∈ L := Ideal.mem_colon_span_singleton.mpr
        (by rw [← neg_neg (x*a), ← e]; exact J.neg_mem y.property)
      exact ⟨⟨x,hx⟩,Prod.ext rfl (Subtype.ext e.symm)⟩
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact Subtype.ext (neg_add_cancel (w.val*a))
  have he' := rTensor_exact C he hg
  let pr := LinearMap.fst T T J
  let inc := LinearMap.inr T T J
  have hpr : pr.comp f = L.subtype := rfl
  have hpi : pr.comp inc = 0 := rfl
  have hgi : (H.subtype.comp g).comp inc = J.subtype := by
    ext y; simp [g,inc]
  have hrel (y : C) (z : J ⊗[T] C)
      (hz : (TensorProduct.lid T C) (J.subtype.rTensor C z) = y * algebraMap T C a) :
      ∃ w : L ⊗[T] C, f.rTensor C w = (1, (0 : J)) ⊗ₜ[T] y - inc.rTensor C z := by
    apply (he' _).mp
    apply hs
    rw [map_zero, ← LinearMap.rTensor_comp_apply]
    apply (TensorProduct.lid T C).injective
    rw [map_zero, map_sub, map_sub, ← LinearMap.rTensor_comp_apply, hgi, hz,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, sub_eq_zero]
    change ((0 : T) + 1 * a) • y = _
    rw [zero_add,one_mul,Algebra.smul_def,mul_comm]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨w,hw⟩ := hrel 0 z (by rw [hz,map_zero,zero_mul])
    have hw0 : w = 0 := by
      apply hc
      change L.subtype.rTensor C w = _
      rw [← hpr,LinearMap.rTensor_comp_apply,hw,tmul_zero,map_sub,map_zero,
        ← LinearMap.rTensor_comp_apply,hpi,LinearMap.rTensor_zero]
      simp
    rw [hw0,map_zero,tmul_zero,zero_sub,eq_comm,neg_eq_zero] at hw
    have hi : Function.Injective (inc.rTensor C) := by
      apply Function.LeftInverse.injective (g := (LinearMap.snd T T J).rTensor C)
      intro x
      rw [← LinearMap.rTensor_comp_apply]
      exact LinearMap.rTensor_id_apply ..
    exact hi (hw.trans (map_zero _).symm)
  · ext y
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := (mem_map_iff J _).mp hy
      obtain ⟨w,hw⟩ := hrel y z hz
      apply (mem_map_iff L _).mpr
      refine ⟨w, ?_⟩
      rw [← hpr,LinearMap.rTensor_comp_apply,hw,map_sub,← LinearMap.rTensor_comp_apply,
        hpi,LinearMap.rTensor_zero,LinearMap.zero_apply,sub_zero,LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
      exact one_smul T y
    · suffices L.map (algebraMap T C) ≤
          (J.map (algebraMap T C)).colon (Ideal.span {algebraMap T C a}) from
        fun hy => Ideal.mem_colon_span_singleton.mp (this hy)
      apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      apply Ideal.mem_colon_span_singleton.mpr
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_colon_span_singleton.mp hb)

end Algebra

section Topology
variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C]

/-- An ideal is closed if its extension by one element and its colon by
the same element are closed. -/
theorem closed_of_colon (J : Ideal C) (a : C) (hJ : J.FG)
    (hs : IsClosed (↑(J ⊔ Ideal.span {a}) : Set C))
    (hc : IsClosed {y : C | y * a ∈ J}) : IsClosed (J : Set C) := by
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  let f := Fintype.linearCombination C v
  let g := LinearMap.mulRight C a
  let k := f.coprod g
  have hf : f.range = J := (Fintype.range_linearCombination _ _).trans hv
  have hg : g.range = Ideal.span {a} := by
    ext x
    exact Ideal.mem_span_singleton'.symm
  have hk : k.range = J ⊔ Ideal.span {a} := by
    rw [LinearMap.range_coprod, hf,hg]
  have _ : (uniformity C).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hcont : Continuous k := (LinearMap.continuous_on_pi f).comp continuous_fst |>.add
    (continuous_snd.mul continuous_const)
  have hcl : IsClosed (Set.range k) := by
    change IsClosed (k.range : Set C)
    rw [hk]
    exact hs
  have hq := isStrictMap_iff_isQuotientMap_rangeFactorization.mp
    (k.isStrictMap_of_isClosed_range_of_isTateRing hcont.continuousAt hcl)
  have hpre : IsClosed ((Subtype.val : Set.range k → C) ⁻¹' (J : Set C)) := by
    apply hq.isCoinducing.isClosed_preimage.mp
    convert hc.preimage (continuous_snd (X := Fin n → C)) using 1
    ext ⟨x,y⟩
    change f x + y * a ∈ J ↔ y * a ∈ J
    have hx : f x ∈ J := hf ▸ LinearMap.mem_range_self f x
    exact J.add_mem_iff_right hx
  have hsub : (J : Set C) ⊆ Set.range k := by
    change J ≤ k.range
    rw [hk]
    exact le_sup_left
  have him := hcl.isClosedEmbedding_subtypeVal.isClosedMap _ hpre
  rw [Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hsub)] at him
  exact him

end Topology

variable {T U : Type} [CommRing T] [IsNoetherianRing T] [CommRing U] [UniformSpace U]
  [IsUniformAddGroup U] [IsTopologicalRing U] [IsTateRing U] [CompleteSpace U] [T2Space U]

/-- The joint condition of closedness and vanishing of the first Tor
on every iterated rational chart is an Oka predicate. -/
theorem ideal_oka (t₀ : T →+* U) : Ideal.IsOka (fun J => IdealCondition J t₀) where
  top := by
    intro C _ _ _ _ t ht
    let _ := t.toAlgebra
    constructor
    · rw [Ideal.map_top]
      exact isClosed_univ
    · let i : T →ₗ[T] (⊤ : Ideal T) := LinearMap.id.codRestrict _ (fun _ => trivial)
      have he : i.comp (⊤ : Ideal T).subtype = LinearMap.id := rfl
      apply Function.LeftInverse.injective (g := i.rTensor C)
      intro x
      rw [← LinearMap.rTensor_comp_apply,he,LinearMap.rTensor_id_apply]
  oka {I a} hs hc := by
    intro C _ _ _ _ t ht
    let _ := t.toAlgebra
    have _ := ht.hausdorff
    have _ := ht.complete
    have _ := ht.addGroup
    obtain ⟨hi,he⟩ := tensor_colon I a (hs ht).2 (hc ht).2
    refine ⟨closed_of_colon _ (t a) (Ideal.FG.map (IsNoetherian.noetherian I) _) ?_ ?_,hi⟩
    · have h := (hs ht).1
      rwa [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at h
    · rw [show {y : C | y*t a ∈ I.map t} = ((I.colon (Ideal.span {a})).map t : Set C) from he]
      exact (hc ht).1

/-- Only prime coefficient ideals need be tested. -/
theorem ideal_of_primes (t₀ : T →+* U)
    (h : ∀ J : Ideal T, J.IsPrime → IdealCondition J t₀) (J : Ideal T) :
    IdealCondition J t₀ := by
  intro C _ _ _ _ t ht
  refine (ideal_oka t₀).forall_of_forall_prime ?_ h J ht
  intro I hI
  exact exists_maximal_of_wellFoundedGT _ ⟨I,hI⟩

end LocalPerfectoid.ScottishBook.Desc32
