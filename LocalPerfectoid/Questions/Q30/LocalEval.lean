module
public import LocalPerfectoid.Questions.Q30.Analytic

/-! # Evaluating a stalk at a norm point

The extension of a norm point to a rational chart pulls the norm on
the target field back to the unique valuation over that point. This
identifies the induced valuation on the full stalk, including its
support. In particular the evaluation homomorphism is local.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Evaluator

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Huber.PairOfDefinition

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    {Ap : Subring A} (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ Ap)
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) (ρ : A →+* K) (hρ : Continuous ρ)
    (v : Evaluator (point hAp ρ hρ) K) (hv : v.f = ρ)

include hv in
theorem comap_onSection (i : Chart P (point hAp ρ hρ)) :
    comap (v.onSection i) (normSpaPoint K).val =
      rationalLocalizationPoint hP i.val.pres (point hAp ρ hρ) i.property := by
  let p := i.val.pres
  let x := point hAp ρ hρ
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let σ := v.onChart p i.property
  have hσ : Continuous σ := (v.extend_unique p i.property).choose_spec.1.1
  have he : σ.comp (toCompletionLoc P p.num p.den _ p.hasDenominatorPower) = ρ :=
    (v.extend_unique p i.property).choose_spec.1.2.trans hv
  have hm : comap σ (normSpaPoint K).val ∈ spa
      (completedPlusSubring P Ap p.num p.den _ p.hasDenominatorPower) := by
    apply comap_mem_spa_completedPlusSubring P Ap p.num p.den _ p.hasDenominatorPower σ hσ
      ((mem_spa_iff _ _).mp (normSpaPoint K).property).1
    rw [he]
    exact mem_spaBasicOpen.mp i.property
  let e := spaCompletedLocalizationHomeomorph P Ap hP p.num p.den _ p.hasDenominatorPower
  have heq : (⟨_, hm⟩ : spa (completedPlusSubring P Ap p.num p.den _ p.hasDenominatorPower)) =
      e.symm ⟨x, mem_spaBasicOpen.mp i.property⟩ := by
    rw [Homeomorph.eq_symm_apply]
    refine Subtype.ext (Subtype.ext ?_)
    simp only [e, spaCompletedLocalizationHomeomorph_apply,
      spaLocToRationalSubset_val, spaComapLoc_val, comap_comap, he]
    rfl
  rw [rationalLocalizationPoint_def, onSection, comap_comp, Function.comp_apply]
  exact congrArg (comap p.completionLocObjCommRingCatIso.hom.hom) (congrArg Subtype.val heq)

variable (f : Stalk P (point hAp ρ hρ) →+* K)
    (hf : ∀ i : Chart P (point hAp ρ hρ), ∀ a, f (germ hAp i a) = v.onSection i a)

include hv hf in
theorem stalk_valuation :
    comap f (normSpaPoint K).val = presentationLimitStalkValuation hAp hP (point hAp ρ hρ) := by
  apply eq_presentationLimitStalkValuation
  intro p hp hx
  let i : Chart P (point hAp ρ hρ) := ⟨⟨p, hp, le_top⟩, hx⟩
  have he : f.comp (germ hAp i) = v.onSection i := RingHom.ext (hf i)
  change comap (germ hAp i) (comap f (normSpaPoint K).val) = _
  rw [comap_comap, he]
  exact comap_onSection P hP hAp ρ hρ v hv i

include hv hf in
theorem ker_eq_supp : RingHom.ker f =
    (presentationLimitStalkValuation hAp hP (point hAp ρ hρ)).supp := by
  rw [← stalk_valuation P hP hAp ρ hρ v hv f hf, supp_comap, supp_eq_valuation_supp]
  ext z
  rw [RingHom.mem_ker, Ideal.mem_comap, Valuation.mem_supp_iff]
  exact (map_eq_zero _).symm

include hP hv hf in
theorem isLocalHom : IsLocalHom f := by
  refine ⟨fun z hz ↦ ?_⟩
  rw [isUnit_iff_notMem_supp_presentationLimitStalkValuation hAp hP,
    ← ker_eq_supp P hP hAp ρ hρ v hv f hf, RingHom.mem_ker]
  exact hz.ne_zero

end ScottishThirty.Evaluator
end
