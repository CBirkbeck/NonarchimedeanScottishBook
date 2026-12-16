module
public import LocalPerfectoid.Questions.Q20.Multiplier
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import TauCeti.RingTheory.Huber.OpenIdeal

/-! # Multipliers for a closed reduced quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
open scoped Pointwise

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000

theorem fg_bounded {R C : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsUniform R] [CommRing C] [TopologicalSpace C]
    [IsTopologicalRing C] [NonarchimedeanAddGroup C] [Algebra R C]
    (hc : Continuous (algebraMap R C)) {I : Submodule (powerBoundedSubring R) C} (hI : I.FG) :
    Huber.IsBounded (I : Set C) := by
  have hb := IsUniform.isBounded_powerBoundedSubring.image_of_isTateRing hc.continuousAt
  obtain ⟨s,rfl⟩ := hI
  apply (hb.mul (isBounded_finite s.finite_toSet)).addSubgroupClosure.subset
  intro x hx
  obtain ⟨f,_,rfl⟩ := Submodule.mem_span_finset.mp hx
  apply AddSubgroup.sum_mem
  intro y hy
  apply AddSubgroup.subset_closure
  exact ⟨_,⟨_,(f y).property,rfl⟩,_,hy,(Algebra.smul_def (f y) y).symm⟩

variable (p : ℕ) [hp : Fact p.Prime]
    {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [Algebra A B] [Module.Finite A B]

include p in
theorem quotient_bounded (hc : Continuous (algebraMap A B))
    (J : Ideal B) (hj : IsClosed (J : Set B)) (hr : J.IsRadical) (hn : J ≠ ⊤) :
    ∃ s : A, algebraMap A B s ∉ J ∧ Huber.IsBounded
      ((fun b ↦ Ideal.Quotient.mk J (algebraMap A B s * b)) '' (plus A B : Set B)) := by
  let I₀ := J.comap (algebraMap A B)
  let I := I₀.radical.closure
  have h₀ : IsClosed (I₀ : Set A) := hj.preimage hc
  have he : I = I₀ := by
    apply SetLike.coe_injective
    rw [Ideal.coe_closure,(hr.comap _).radical,h₀.closure_eq]
  let R := A ⧸ I
  let C := B ⧸ J
  have : IsClosed (I : Set A) := isClosed_closure
  let : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace R := QuotientAddGroup.completeSpace_right A I.toAddSubgroup
  have : IsPerfectoidTateRing p R := perfectoid_radical_quotient p I₀
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr (he ▸ Ideal.comap_ne_top _ hn)
  have : IsUniform R := IsPerfectoidTateRing.isUniform p
  let : Algebra R C := Ideal.Quotient.algebraQuotientOfLEComap he.le
  have : IsScalarTower A R C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite A C :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A J).toLinearMap
      (Ideal.Quotient.mkₐ_surjective A J)
  have : Module.Finite R C := Module.Finite.of_restrictScalars_finite A R C
  have : IsReduced C := (Ideal.isRadical_iff_quotient_reduced J).mp hr
  let i := Ideal.Quotient.mk I
  let q := Ideal.Quotient.mk J
  have hi : Injective (algebraMap R C) := by
    intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    rw [he,Ideal.mem_comap,map_sub]
    exact Ideal.Quotient.eq.mp hab
  have hq := (QuotientRing.isOpenQuotientMap_mk J).continuous
  have ht := QuotientRing.isOpenQuotientMap_mk I
  have hu : Continuous (algebraMap R C) :=
    ht.isQuotientMap.continuous_iff.mpr (hq.comp hc)
  obtain ⟨s,hs,K,hK,hk⟩ := multiplier p hi
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨s,fun h ↦ hs (Ideal.Quotient.eq_zero_iff_mem.mpr (he.ge h)),?_⟩
  apply (fg_bounded hu hK).subset
  rintro _ ⟨b,hb,rfl⟩
  let g := i.restrict (powerBoundedSubring A) (powerBoundedSubring R) fun _ h ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp h).map_of_isTateRing
      ht.continuous.continuousAt)
  have hm : (algebraMap (powerBoundedSubring R) C).comp g =
      q.comp (algebraMap (powerBoundedSubring A) B) := RingHom.ext fun _ ↦ rfl
  have hv := hk (q b) (IsIntegral.map_of_comp_eq g q hm
    (show IsIntegral (powerBoundedSubring A) b from hb))
  rw [Algebra.smul_def] at hv
  change q (algebraMap A B s * b) ∈ K
  rw [map_mul]
  exact hv

include p in
/-- The multiplier times the quotient map is continuous for the
uniform topology on the source and the quotient topology on the target. -/
theorem quotient_tendsto (hc : Continuous (algebraMap A B))
    (J : Ideal B) (hj : IsClosed (J : Set B)) (hr : J.IsRadical) (hn : J ≠ ⊤)
    {w : powerBoundedSubring A} (hw : IsPseudoUniformizer (w:A))
    {L : Filter B} (hb : L.HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B)) :
    ∃ s : A, algebraMap A B s ∉ J ∧
      Tendsto (fun b ↦ Ideal.Quotient.mk J (algebraMap A B s * b)) L (𝓝 0) := by
  obtain ⟨s,hs,hM⟩ := quotient_bounded p hc J hj hr hn
  refine ⟨s,hs,?_⟩
  intro U hU
  have hv := (hw.map hc).map (QuotientRing.isOpenQuotientMap_mk J).continuous
  obtain ⟨n,hn⟩ := hM.exists_pow_mul_subset hv.isTopologicallyNilpotent hU
  rw [Filter.mem_map]
  refine hb.mem_iff.mpr ⟨n,trivial,?_⟩
  intro b h
  obtain ⟨u,rfl⟩ := (Envelope.mem_nhd (A := A) (w:=w) n b).mp h
  apply hn
  refine ⟨_,Set.mem_singleton _,_,⟨_,u.property,rfl⟩,?_⟩
  simp only [map_pow,map_mul,mul_left_comm]

end ScottishTwenty.Ordinary
end
