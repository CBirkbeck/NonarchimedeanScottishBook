module
public import LocalPerfectoid.Questions.Q20.OrdinaryInjective
public import LocalPerfectoid.Questions.Q20.ConductorRadical

/-! # The closed conductor forces equality with the uniform completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

/-- A scalar improving the topology on a quotient carries the entire
dense extension into the quotient by completeness. -/
theorem image_multiplier {B C D E : Type} [CommRing B] [CommRing C] [CommRing D]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [FirstCountableTopology E]
    [UniformSpace C] [IsUniformAddGroup C] [CompleteSpace C]
    [TopologicalSpace D] [T2Space D] (f : B →+* E) (hd : DenseRange f)
    (g : B →+* C) (u : B)
    (hu : Tendsto (fun b ↦ g (u*b)) ((𝓝 (0:E)).comap f) (𝓝 (0:C)))
    (φ : C →+* D) (hφ : Continuous φ) (ψ : E →+* D) (hψ : Continuous ψ)
    (he : ∀ x, ψ (f x) = φ (g x)) (y : E) : ψ (f u*y) ∈ Set.range φ := by
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_seq_limit.mp (hd y)
  choose b hb using ha
  have ht : Tendsto (fun n ↦ f (b n)) atTop (𝓝 y) := by
    simpa only [hb] using ha'
  let c (n : ℕ) := g (u*b n)
  have hC : CauchySeq c := by
    rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff,
      ←prod_atTop_atTop_eq]
    have hl : Tendsto (fun t : ℕ × ℕ ↦ b t.1 - b t.2)
        (atTop ×ˢ atTop) ((𝓝 (0:E)).comap f) := by
      rw [tendsto_comap_iff]
      simpa only [Function.comp_def,map_sub,sub_self] using
        (ht.comp (tendsto_fst (g:=atTop))).sub (ht.comp (tendsto_snd (f:=atTop)))
    simpa only [Function.comp_def,Prod.map,c,mul_sub,map_sub] using hu.comp hl
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨v,tendsto_nhds_unique (hφ.continuousAt.tendsto.comp hv) ?_⟩
  have hy := hψ.continuousAt.tendsto.comp (ht.const_mul (f u))
  have h (n : ℕ) : φ (c n) = ψ (f u * f (b n)) := by rw [←map_mul,he]
  exact hy.congr (fun n ↦ (h n).symm)

variable (p : ℕ) [hp : Fact p.Prime]
    {A B E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [Algebra A B] [Module.Finite A B]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]

include p in
theorem surjective (hc : Continuous (algebraMap A B))
    {w : powerBoundedSubring A} (hw : IsPseudoUniformizer (w:A))
    (f : B →+* E) (hf : Continuous f) (hd : DenseRange f)
    (hb : ((𝓝 (0:E)).comap f).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (parameter B w) B n : Set B)))
    (hr : (conductorIdeal f).IsRadical)
    (hclosed : IsClosed {x : E | ∀ y, x*y ∈ Set.range f}) : Surjective f := by
  let J := conductorIdeal f
  let I := J.comap f
  have hJ : IsClosed (J : Set E) := hclosed
  have hI : IsClosed (I : Set B) := hJ.preimage hf
  suffices I = ⊤ by
    have h : f 1 ∈ J := show (1:B) ∈ I by rw [this]; trivial
    intro y
    change y ∈ Set.range f
    simpa only [map_one,one_mul] using (show f 1 * y ∈ Set.range f from h y)
  by_contra hn
  obtain ⟨s,hs,hL⟩ := quotient_tendsto p hc I hI (hr.comap f) hn hw hb
  apply hs
  let : UniformSpace (B ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (B ⧸ I) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (B ⧸ I) := QuotientAddGroup.completeSpace_right B I.toAddSubgroup
  let φ : (B ⧸ I) →+* (E ⧸ J) := Ideal.quotientMap J f le_rfl
  let ψ := Ideal.Quotient.mk J
  have hψ := (QuotientRing.isOpenQuotientMap_mk J).continuous
  have hφ : Continuous φ :=
    (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr (hψ.comp hf)
  intro y
  obtain ⟨x,hx⟩ := image_multiplier f hd (Ideal.Quotient.mk I) (algebraMap A B s)
    hL φ hφ ψ hψ (fun _ ↦ rfl) y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : f (algebraMap A B s) * y - f x ∈ J := Ideal.Quotient.eq.mp hx.symm
  obtain ⟨z,hz⟩ := conductor_mem f he
  exact ⟨z+x,by rw [map_add,hz,sub_add_cancel]⟩

end ScottishTwenty.Ordinary
end
