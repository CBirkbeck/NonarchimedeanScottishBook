module
public import LocalPerfectoid.Questions.Q30.Analytic

/-! # Factoring stalk elements through auxiliary complete rings

A continuous map from the base into a complete ring can be used both
to restrict a given rational section and to return to the stalk.
The return homomorphism can be fixed independently of that section.
Compatibility on a common refinement then recovers the original germ.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Huber.PairOfDefinition
open CategoryTheory

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (P : PairOfDefinition A) {Ap : Subring A} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    {x : spa Ap}

variable {P} in
def chartMap (i : Chart P x) : A →+* Section i.val.pres :=
  let p := i.val.pres
  letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  p.completionLocObjCommRingCatIso.inv.hom.comp
    (toCompletionLoc P p.num p.den _ p.hasDenominatorPower)

variable {P} in
theorem res_completion {i j : Chart P x}
    (h : spaBasicOpen Ap j.val.pres.num j.val.pres.den ≤
      spaBasicOpen Ap i.val.pres.num i.val.pres.den) (a : Section i.val.pres) :
    let p := i.val.pres
    let q := j.val.pres
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    q.completionLocObjCommRingCatIso.hom.hom (res hAp h a) =
      ringHomOfRationalSubsetSubset P Ap hAp p.num p.den _ p.hasDenominatorPower
        q.num q.den _ q.hasDenominatorPower (spaBasicOpen_le_spaBasicOpen_iff.mp h)
        (p.completionLocObjCommRingCatIso.hom.hom a) := by
  let p := i.val.pres
  let q := j.val.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  dsimp only
  rw [res, ← CommRingCat.comp_apply,
    map_homOfRationalSubsetSubset_comp_completionLocObjCommRingCatIso_hom hAp
      (spaBasicOpen_le_spaBasicOpen_iff.mp h), CommRingCat.comp_apply, CommRingCat.ofHom_apply]

variable {P} in
theorem res_chartMap {i j : Chart P x}
    (h : spaBasicOpen Ap j.val.pres.num j.val.pres.den ≤
      spaBasicOpen Ap i.val.pres.num i.val.pres.den) (a : A) :
    res hAp h (chartMap i a) = chartMap j a := by
  let p := i.val.pres
  let q := j.val.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  apply (ConcreteCategory.bijective_of_isIso q.completionLocObjCommRingCatIso.hom).injective
  rw [res_completion hAp (i := i) (j := j), chartMap, chartMap, RingHom.comp_apply,
    RingHom.comp_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact DFunLike.congr_fun (ringHomOfRationalSubsetSubset_comp_toCompletionLoc
    P Ap hAp _ _ _ _ _ _ _ _ (spaBasicOpen_le_spaBasicOpen_iff.mp h)) a

/-- The structure map of the base to the actual stalk. -/
def baseGerm (x : spa Ap) : A →+* Stalk P x :=
  let i := (presentation_le_one P (x := x) (u := 1) (map_one _).le).choose
  (germ hAp i).comp (chartMap i)

variable {P} in
theorem chartMap_germ (i : Chart P x) (a : A) :
    germ hAp i (chartMap i a) = baseGerm P hAp x a := by
  let j := (presentation_le_one P (x := x) (u := 1) (map_one _).le).choose
  obtain ⟨k, hi, hj⟩ := common_chart i j
  change _ = germ hAp j (chartMap j a)
  rw [← germ_res hAp hi, ← germ_res hAp hj, res_chartMap hAp (j := k), res_chartMap hAp (j := k)]

variable {B : Type} [CommRing B] [UniformSpace B]

/-- A return map to the stalk obtained through a single rational chart,
independent of any section subsequently supplied. -/
def Factors (x : spa Ap) (f : A →+* B) (g : B →+* Stalk P x) : Prop :=
  ∃ j : Chart P x,
    let q := j.val.pres
    letI := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    ∃ h : B →+* UniformSpace.Completion (Localization.Away q.den),
      Continuous h ∧ h.comp f = toCompletionLoc P q.num q.den _ q.hasDenominatorPower ∧
      g = (germ hAp j).comp (q.completionLocObjCommRingCatIso.inv.hom.comp h)

theorem factor_of_bounded (f : A →+* B) (u : A) (hu : x.val.valuation u ≤ 1)
    (huniv : ∀ (C : Type) [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
      [NonarchimedeanRing C] [T2Space C] [CompleteSpace C] (l : A →+* C),
      Continuous l → IsPowerBounded (l u) → ∃ h : B →+* C, Continuous h ∧ h.comp f = l) :
    ∃ g : B →+* Stalk P x, Factors P hAp x f g := by
  obtain ⟨j, hj, hju⟩ := presentation_le_one P hu
  let q := j.val.pres
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isHuberRing_completion_locTopology P q.num q.den _ q.hasDenominatorPower
  let l := toCompletionLoc P q.num q.den _ q.hasDenominatorPower
  have hl : IsPowerBounded (l u) := by
    have h1 : IsUnit (l 1) := isUnit_one.map l
    have hq : q.den = 1 := hj
    have hpb := isPowerBounded_toCompletionLoc_mul_unit_inv P q.num q.den _
      q.hasDenominatorPower (a := 1) (r := 1) (by rw [hq, mul_one]) h1 (t := u)
      (by rw [mul_one]; exact hju)
    have he : h1.unit = 1 := Units.ext (map_one l)
    rw [he, inv_one, Units.val_one, mul_one] at hpb
    exact hpb
  obtain ⟨h, hc, he⟩ := huniv _ l
    (continuous_toCompletionLoc P q.num q.den _ q.hasDenominatorPower) hl
  exact ⟨_, j, h, hc, he, rfl⟩

variable {P hAp} {f : A →+* B} {g : B →+* Stalk P x}
theorem Factors.comp (hg : Factors P hAp x f g) : g.comp f = baseGerm P hAp x := by
  obtain ⟨j, h, hc, he, rfl⟩ := hg
  rw [RingHom.comp_assoc, RingHom.comp_assoc, he]
  exact RingHom.ext (chartMap_germ hAp j)

/-- The two routes through the given rational presentation and the
chart underlying the return map agree on a common refinement. -/
theorem Factors.germ_eq (hg : Factors P hAp x f g) (i : Chart P x) (a : Section i.val.pres) :
    let p := i.val.pres
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    ∀ r : UniformSpace.Completion (Localization.Away p.den) →+* B, Continuous r →
      r.comp (toCompletionLoc P p.num p.den _ p.hasDenominatorPower) = f →
      g (r (p.completionLocObjCommRingCatIso.hom.hom a)) = germ hAp i a := by
  obtain ⟨j, h, hc, he, rfl⟩ := hg
  obtain ⟨k, hi, hj⟩ := common_chart i j
  let p := i.val.pres
  let q := j.val.pres
  let s := k.val.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let _ := locUniformSpace P s.num s.den _ s.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P s.num s.den _ s.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P s.num s.den _ s.hasDenominatorPower
  dsimp only
  intro r hr hr'
  let h₁ := spaBasicOpen_le_spaBasicOpen_iff.mp hi
  let h₂ := spaBasicOpen_le_spaBasicOpen_iff.mp hj
  let r₁ := ringHomOfRationalSubsetSubset P Ap hAp p.num p.den _ p.hasDenominatorPower
    s.num s.den _ s.hasDenominatorPower h₁
  let r₂ := ringHomOfRationalSubsetSubset P Ap hAp q.num q.den _ q.hasDenominatorPower
    s.num s.den _ s.hasDenominatorPower h₂
  have hcomp : r₂.comp (h.comp r) = r₁ := by
    apply completion_locTopology_ringHom_ext_of_continuous P p.num p.den _ p.hasDenominatorPower
      _ _ ((continuous_ringHomOfRationalSubsetSubset P Ap hAp _ _ _ _ _ _ _ _ h₂).comp
        (hc.comp hr)) (continuous_ringHomOfRationalSubsetSubset P Ap hAp _ _ _ _ _ _ _ _ h₁)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hr', he]
    exact (ringHomOfRationalSubsetSubset_comp_toCompletionLoc P Ap hAp _ _ _ _ _ _ _ _ h₂).trans
      (ringHomOfRationalSubsetSubset_comp_toCompletionLoc P Ap hAp _ _ _ _ _ _ _ _ h₁).symm
  rw [RingHom.comp_apply, RingHom.comp_apply, ← germ_res hAp hj, ← germ_res hAp hi]
  apply congrArg (germ hAp k)
  apply (ConcreteCategory.bijective_of_isIso s.completionLocObjCommRingCatIso.hom).injective
  rw [res_completion hAp (i := j) (j := k), res_completion hAp (i := i) (j := k),
    Iso.inv_hom_id_apply]
  exact DFunLike.congr_fun hcomp _

variable {K : Type} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [NonarchimedeanRing K] [T2Space K] [CompleteSpace K]

/-- If the map into the auxiliary ring has dense range, evaluation
agrees on every element of that ring. -/
theorem Factors.eval (hg : Factors P hAp x f g) (hd : DenseRange f)
    (v : Evaluator x K) (f₀ : Stalk P x →+* K)
    (hf₀ : ∀ j : Chart P x, ∀ a, f₀ (germ hAp j a) = v.onSection j a)
    (w : B →+* K) (hw : Continuous w) (he : w.comp f = v.f) :
    f₀.comp g = w := by
  obtain ⟨j, h, hc, he', rfl⟩ := hg
  let q := j.val.pres
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have hv := (v.extend_unique q j.property).choose_spec.1
  have h₁ : (v.onChart q j.property).comp h = w := by
    have h₂ : ((v.onChart q j.property).comp h).comp f = w.comp f := by
      rw [RingHom.comp_assoc, he', he]
      exact hv.2
    exact DFunLike.ext' (hd.equalizer (hv.1.comp hc) hw (congrArg DFunLike.coe h₂))
  refine RingHom.ext fun b ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hf₀,
    Evaluator.onSection, RingHom.comp_apply, Iso.inv_hom_id_apply]
  exact DFunLike.congr_fun h₁ b

variable (P hAp) in
/-- A germ is represented in every sufficiently small complete
auxiliary algebra. The element chosen there works for all return maps
and all continuous evaluations, with no density assumption. -/
theorem factor_germ (z : Stalk P x) :
    ∃ i : Chart P x, ∀ (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [NonarchimedeanRing B] [T2Space B] [CompleteSpace B] (f : A →+* B),
      Continuous f → ∀ hu : IsUnit (f i.val.pres.den),
      (∀ t ∈ i.val.pres.num, IsPowerBounded (f t * ↑hu.unit⁻¹)) →
      ∃ y : B, (∀ g : B →+* Stalk P x, Factors P hAp x f g → g y = z) ∧
        ∀ (K : Type) [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
          [NonarchimedeanRing K] [T2Space K] [CompleteSpace K]
          (v : Evaluator x K) (f₀ : Stalk P x →+* K),
          (∀ j : Chart P x, ∀ a, f₀ (germ hAp j a) = v.onSection j a) →
          ∀ w : B →+* K, Continuous w → w.comp f = v.f → f₀ z = w y := by
  obtain ⟨p, hp, hx, a, rfl⟩ := exists_presentationLimitRationalGerm_eq hAp x z
  let i : Chart P x := ⟨⟨p, hp, le_top⟩, hx⟩
  refine ⟨i, ?_⟩
  intro B _ _ _ _ _ _ f hf hu hb
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := existsUnique_continuous_ringHom_completion_locTopology
    P p.num p.den _ p.hasDenominatorPower hf.continuousAt hu hb
  refine ⟨r (p.completionLocObjCommRingCatIso.hom.hom a),
    fun g hg ↦ hg.germ_eq i a r hr hr', ?_⟩
  intro K _ _ _ _ _ _ v f₀ hf₀ w hw he
  have h₀ : w.comp r = v.onChart p hx := by
    apply (v.extend_unique p hx).choose_spec.2
    refine ⟨hw.comp hr, ?_⟩
    rw [RingHom.comp_assoc, hr', he]
  change f₀ (germ hAp i a) = _
  rw [hf₀, Evaluator.onSection, RingHom.comp_apply]
  exact DFunLike.congr_fun h₀.symm _

end ScottishThirty
end
