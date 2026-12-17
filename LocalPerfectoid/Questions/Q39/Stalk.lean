module

public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
public import LocalPerfectoid.Questions.Q39.Center
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Plus.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.LocalRing
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.BaseChange

/-! # Comparison at a center modulo powers of a pseudouniformizer

The maps from chart rings and their localizations take values in the
actual integral stalk. Every class is represented on a three-generator
chart. Divisibility in the stalk is detected on a single product chart.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center

open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Topology UniformSpace

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (x : spa R)

abbrev Stalk (P : PairOfDefinition B) (x : spa R) :=
  ↥((presentationLimitPresheafInCommRingCat P R).stalk x)

abbrev PlusStalk := ↥((presentationLimitPlusPresheaf hR hP).stalk x)

/-- The integral stalk maps to the analytic stalk. -/
def ambient : PlusStalk hR hP x →+* Stalk P x :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat (X := TopCat.of ↥(spa R)) x).map
    (presentationLimitPlusPresheafι hR hP)).hom

/-- Evaluation of a section of the completed rational ring in the stalk. -/
def germ (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set B) : Set B))
    (hx : x ∈ spaBasicOpen R p.num p.den) :
    letI := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    Completion (Localization.Away p.den) →+* Stalk P x :=
  ((Presentation.completionLocObjCommRingCatIso p).inv ≫
    presentationLimitRationalGerm hR p hp x hx).hom

def base (P : PairOfDefinition B) : B →+* Stalk P x :=
  let p := Presentation.trivial P
  ((forget₂ TopCommRingCat CommRingCat).map p.toCompletionLocTopHom ≫
    presentationLimitRationalGerm hR p (by simp [p]) x
      (mem_spaBasicOpen.mpr (by simp [p]))).hom

theorem germ_base (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set B) : Set B))
    (hx : x ∈ spaBasicOpen R p.num p.den) :
    letI := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    (germ hR x p hp hx).comp (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower) =
      base hR x P := by
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  let q := Presentation.trivial P
  have hq : IsOpen (Ideal.span (q.num : Set B) : Set B) := by simp [q]
  have hle : spaBasicOpen R p.num p.den ≤ spaBasicOpen R q.num q.den := by simp [q]
  have e := presentationLimitRationalGerm_res hR q p hq hp hle x hx
  have eg := toCompletionLocTopHom_comp_homOfRationalSubsetSubset hR
    (p := q) (q := p) (spaBasicOpen_le_spaBasicOpen_iff.mp hle)
  let F := forget₂ TopCommRingCat CommRingCat
  have hh : F.map p.toCompletionLocTopHom ≫ presentationLimitRationalGerm hR p hp x hx =
      F.map q.toCompletionLocTopHom ≫ presentationLimitRationalGerm hR q hq x (hle hx) := by
    rw [← eg, Functor.map_comp, Category.assoc]
    exact congrArg ((F.map q.toCompletionLocTopHom) ≫ ·) e
  rw [Presentation.toCompletionLocTopHom_eq p, Functor.map_comp, Category.assoc] at hh
  rw [germ, Presentation.completionLocObjCommRingCatIso_inv]
  exact congrArg CommRingCat.Hom.hom hh

theorem comap_base :
    comap (base hR x P) (presentationLimitStalkValuation hR hP x) = x.val := by
  let p := Presentation.trivial P
  have hp : IsOpen (Ideal.span (p.num : Set B) : Set B) := by simp [p]
  have hx : x ∈ spaBasicOpen R p.num p.den := by simp [p]
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  rw [← germ_base hR x p hp hx]
  exact comap_presentationLimitStalkValuation hR hP p hp x hx

theorem ambient_injective : Function.Injective (ambient hR hP x) := by
  refine TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    (f := presentationLimitPlusPresheafι hR hP) (fun U ↦ ?_) x
  rw [presentationLimitPlusPresheafι_app]
  intro a b hab
  apply (eqToIso (presentationLimitPlusPresheaf_obj hR hP
    (Opposite.op U))).commRingCatIsoToRingEquiv.injective
  exact Subtype.ext hab

theorem ambient_mem (a : PlusStalk hR hP x) :
    ambient hR hP x a ∈ (presentationLimitStalkValuation hR hP x).valuation.integer := by
  let F := presentationLimitPlusPresheaf hR hP
  obtain ⟨U, hx, y, rfl⟩ := F.exists_germ_eq a
  rw [Valuation.mem_integer_iff, ← map_one (presentationLimitStalkValuation hR hP x).valuation,
    valuation_le_iff]
  have he := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (presentationLimitPlusPresheafι hR hP) y
  change ambient hR hP x (F.germ U x hx y) = _ at he
  rw [he]
  apply (mem_presentationLimitPlusSubring_iff hR hP).mp _ x hx
  rw [presentationLimitPlusPresheafι_app]
  exact ((eqToIso (presentationLimitPlusPresheaf_obj hR hP
    (Opposite.op U))).commRingCatIsoToRingEquiv y :
    presentationLimitPlusSubring hR hP U).property

theorem ambient_germ (U : Opens ↥(spa R)) (hx : x ∈ U)
    (a : presentationLimitPlusSubring hR hP U) :
    ∃ z : PlusStalk hR hP x, ambient hR hP x z =
      (presentationLimitPresheafInCommRingCat P R).germ U x hx a.val := by
  let e := (eqToIso (presentationLimitPlusPresheaf_obj hR hP
    (Opposite.op U))).commRingCatIsoToRingEquiv
  let y := e.symm a
  refine ⟨(presentationLimitPlusPresheaf hR hP).germ U x hx y, ?_⟩
  have he := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (presentationLimitPlusPresheafι hR hP) y
  refine he.trans ?_
  rw [presentationLimitPlusPresheafι_app]
  exact congrArg (fun z : presentationLimitPlusSubring hR hP U ↦
    (presentationLimitPresheafInCommRingCat P R).germ U x hx z.val) (e.apply_symm_apply a)

theorem ambient_rational (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set B) : Set B))
    (hx : x ∈ spaBasicOpen R p.num p.den) :
    letI := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    ∀ a ∈ P.completedPlusSubring R p.num p.den _ p.hasDenominatorPower,
      ∃ z : PlusStalk hR hP x, ambient hR hP x z = germ hR x p hp hx a := by
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  intro a ha
  rw [← comap_presentationLimitPlusSubring_spaBasicOpen hR hP p hp, Subring.mem_comap] at ha
  rw [germ, presentationLimitRationalGerm_def, ← Category.assoc]
  exact ambient_germ hR hP x _ hx ⟨_, ha⟩

/-- Approximation of any analytic germ by an algebraic fraction. The
error is already divisible in the stalk of the actual plus presheaf. -/
theorem approximate {π : R} (ho : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) (n : ℕ) (u : Stalk P x) :
    ∃ (a b : R), x.val.valuation b ≠ 0 ∧ ∃ e : PlusStalk hR hP x,
      (u - base hR x P π ^ n * ambient hR hP x e) * base hR x P b = base hR x P a := by
  obtain ⟨p, hp, hx, v, rfl⟩ := exists_presentationLimitRationalGerm_eq hR x u
  let S := Localization.Away p.den
  let _ := P.locUniformSpace p.num p.den S p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den S p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den S p.hasDenominatorPower
  let ρ := P.toCompletionLoc p.num p.den S p.hasDenominatorPower
  let V := P.completedPlusSubring R p.num p.den S p.hasDenominatorPower
  let g := germ hR x p hp hx
  have hbase (a : B) : g (ρ a) = base hR x P a :=
    DFunLike.congr_fun (germ_base hR x p hp hx) a
  have hv : IsOpen (V : Set (Completion S)) := P.isOpen_completedPlusSubring R
    (fun j _ ↦ hP j.property) _ _ _ _
  let E := (Presentation.completionLocObjCommRingCatIso p).symm.commRingCatIsoToRingEquiv
  obtain ⟨w, rfl⟩ := E.surjective v
  have hu := (hπ.isUnit.map ρ).pow n
  let F := fun t : Completion S ↦ (↑hu.unit⁻¹ : Completion S) * (w - t)
  have hF : Continuous F := continuous_const.mul (continuous_const.sub continuous_id)
  obtain ⟨z, hz⟩ := Completion.denseRange_coe.exists_mem_open (hv.preimage hF)
    ⟨w, show F w ∈ V by simp [F]⟩
  obtain ⟨e, he⟩ := ambient_rational hR hP x p hp hx _ (show F z ∈ V from hz)
  obtain ⟨k, a, heq⟩ := IsLocalization.Away.surj p.den z
  have eq : (w - ρ π ^ n * F z) * ρ p.den ^ k = ρ a := by
    have he' : ρ π ^ n * F z = w - (z : Completion S) := by
      unfold F
      rw [← mul_assoc, hu.mul_val_inv, one_mul]
    rw [he', sub_sub_cancel, P.toCompletionLoc_apply, P.toCompletionLoc_apply]
    have h := congrArg (Completion.coeRingHom : S →+* Completion S) heq
    simp only [map_mul, map_pow] at h
    exact h
  have hc (b : B) : ∀ᶠ l : ℕ in Filter.atTop, (π : B) ^ l * b ∈ R := by
    have ht : Filter.Tendsto (fun l : ℕ ↦ (π : B) ^ l) Filter.atTop (𝓝 0) :=
      hπ.isTopologicallyNilpotent
    have hb := ht.mul_const b
    rw [zero_mul] at hb
    exact hb.eventually (ho.mem_nhds R.zero_mem)
  obtain ⟨m, ha, hb⟩ := ((hc a).and (hc (p.den ^ k))).exists
  have hd : x.val.valuation p.den ≠ 0 := by
    have h := ((mem_rationalSubset_iff R _ _ _).mp (mem_spaBasicOpen.mp hx)).2.2
    rwa [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, ?_, e, ?_⟩
  · rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ ((hπ.isUnit.map x.val.valuation).ne_zero)) (pow_ne_zero _ hd)
  · change (g w - base hR x P π ^ n * ambient hR hP x e) *
      base hR x P ((π : B) ^ m * p.den ^ k) = base hR x P ((π : B) ^ m * a)
    rw [he, ← hbase, ← hbase, ← hbase]
    change (g w - g (ρ π) ^ n * g (F z)) * g _ = g _
    rw [← map_pow, ← map_mul, ← map_sub, ← map_mul, map_mul ρ, map_pow ρ p.den, mul_left_comm, eq,
      map_mul ρ]

theorem valuation_base_le (a b : B) :
    (presentationLimitStalkValuation hR hP x).valuation (base hR x P a) ≤
      (presentationLimitStalkValuation hR hP x).valuation (base hR x P b) ↔
    x.val.valuation a ≤ x.val.valuation b := by
  rw [valuation_le_iff, ← comap_vle, comap_base, valuation_le_iff]

include hP in
theorem base_unit (b : B) (hb : x.val.valuation b ≠ 0) :
    IsUnit (base hR x P b) := by
  rw [isUnit_iff_notMem_supp_presentationLimitStalkValuation hR hP, mem_supp_iff,
    ← map_zero (base hR x P), ← comap_vle, comap_base, ← valuation_le_iff, map_zero,
    nonpos_iff_eq_zero]
  exact hb

omit [IsTopologicalRing B] in
theorem small_power {b : R} {π : R} (hπ : IsPseudoUniformizer (π : B))
    (hb : x.val.valuation b ≠ 0) :
    ∃ l : ℕ, x.val.valuation ((π ^ l : R) : B) ≤ x.val.valuation b := by
  have hc := (TauCeti.ValuationSpectrum.isContinuous_def _).mp
    ((mem_spa_iff _ _).mp x.property).1
  have hu : IsOpen {z | x.val.valuation z < x.val.valuation b} :=
    Valuation.isContinuous_def.mp hc b
  obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    (v := x.val.valuation) (γ := x.val.valuation b)
    (hu.mem_nhds (show x.val.valuation 0 < x.val.valuation b by
      rw [map_zero]; exact pos_iff_ne_zero.mpr hb)) hπ.isTopologicallyNilpotent
  exact ⟨n, by rw [Subring.coe_pow, map_pow]; exact hn.le⟩

/-- The rational function a/b, when defined and integral at the given
point, has a germ in the integral structure presheaf. -/
theorem lift_fraction {π : R} (hπ : IsPseudoUniformizer (π : B))
    {a b : R} (hb : x.val.valuation b ≠ 0) (ha : x.val.valuation a ≤ x.val.valuation b)
    {v : Stalk P x} (he : v * base hR x P b = base hR x P a) :
    ∃ z : PlusStalk hR hP x, ambient hR hP x z = v := by
  classical
  obtain ⟨l, hl⟩ := small_power x hπ hb
  let T : Finset B := {(a : B), ((π ^ l : R) : B)}
  have htop : Ideal.span (T : Set B) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show ((π ^ l : R) : B) ∈ T by simp [T]))
      (by rw [Subring.coe_pow]; exact hπ.isUnit.pow l)
  have hp : IsOpen (Ideal.span (T : Set B) : Set B) := by rw [htop]; exact isOpen_univ
  let p : Presentation P := ⟨T, b, P.hasDenominatorPower_of_isOpen_span T b _ hp⟩
  have hx : x ∈ spaBasicOpen R p.num p.den := by
    refine mem_spaBasicOpen.mpr ((mem_rationalSubset_iff _ T (b : B) _).mpr
      ⟨x.property, ?_, ?_⟩)
    · intro a' ha'
      apply (valuation_le_iff _ _ _).mp
      rcases Finset.mem_insert.mp ha' with rfl | hh
      · exact ha
      rwa [Finset.mem_singleton.mp hh]
    · rwa [← valuation_le_iff, map_zero, nonpos_iff_eq_zero]
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  obtain ⟨z, hz⟩ := ambient_rational hR hP x p hp hx _
    (P.divBy_mem_completedPlusSubring R p.num p.den _ p.hasDenominatorPower
      (t := a) (show (a : B) ∈ T by simp [T]))
  refine ⟨z, (base_unit hR hP x b hb).mul_left_inj.mp ?_⟩
  rw [he, hz, ← germ_base hR x p hp hx]
  exact P.map_divBy_mul_toCompletionLoc p.num p.den _ p.hasDenominatorPower a
    (germ hR x p hp hx)

/-- The ambient valuation ring is the genuine plus stalk. In particular,
taking pointwise bounded sections and taking the stalk commute here. -/
theorem ambient_range {π : R} (ho : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) :
    (ambient hR hP x).range = (presentationLimitStalkValuation hR hP x).valuation.integer := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    exact ambient_mem hR hP x a
  intro hu
  obtain ⟨a, b, hb, e, he⟩ := approximate hR hP x ho hπ 0 u
  rw [pow_zero, one_mul] at he
  have ha : x.val.valuation a ≤ x.val.valuation b := by
    rw [← valuation_base_le hR hP x, ← he, map_mul]
    have h := (presentationLimitStalkValuation hR hP x).valuation.integer.sub_mem hu
      (ambient_mem hR hP x e)
    rw [Valuation.mem_integer_iff] at h
    exact (mul_le_mul' h le_rfl).trans (by rw [one_mul])
  obtain ⟨z, hz⟩ := lift_fraction hR hP x hπ hb ha he
  exact ⟨z + e, by rw [map_add, hz, sub_add_cancel]⟩

section Chart

variable {π : R} (hπ : IsPseudoUniformizer (π : B)) {I J : Ideal R} {d c : R}

def intoPlus {S : Type*} [CommRing S] (f : S →+* Stalk P x)
    (hf : ∀ s, f s ∈ (ambient hR hP x).range) : S →+* PlusStalk hR hP x where
  toFun a := (hf a).choose
  map_zero' := ambient_injective hR hP x ((hf 0).choose_spec.trans (by rw [map_zero, map_zero]))
  map_one' := ambient_injective hR hP x ((hf 1).choose_spec.trans (by rw [map_one, map_one]))
  map_add' a b := ambient_injective hR hP x ((hf _).choose_spec.trans
    (by rw [map_add, map_add, (hf a).choose_spec, (hf b).choose_spec]))
  map_mul' a b := ambient_injective hR hP x ((hf _).choose_spec.trans
    (by rw [map_mul, map_mul, (hf a).choose_spec, (hf b).choose_spec]))

def plusBase : R →+* PlusStalk hR hP x :=
  intoPlus hR hP x ((base hR x P).comp R.subtype) fun a ↦
    lift_fraction hR hP x hπ (b := 1) (a := a) (by simp)
      (by simpa only [Subring.coe_one, map_one] using
        valuation_le_one_of_mem_spa x.property a.property)
      (by simp)

theorem ambient_plusBase (a : R) :
    ambient hR hP x (plusBase hR hP x hπ a) = base hR x P a := by
  unfold plusBase
  exact (show ∀ (hf : ∀ a, ((base hR x P).comp R.subtype) a ∈ (ambient hR hP x).range),
    ambient hR hP x (intoPlus hR hP x _ hf a) = base hR x P a from
      fun hf ↦ (hf a).choose_spec) _

def chartAmbient (hx : x ∈ domain I d) : Ring I d →+* Stalk P x :=
  (IsLocalization.Away.lift d (g := (base hR x P).comp R.subtype)
    (base_unit hR hP x _ hx.1)).comp (Ring I d).val.toRingHom

theorem chartAmbient_base (hx : x ∈ domain I d) (a : R) :
    chartAmbient hR hP x hx (algebraMap R (Ring I d) a) = base hR x P a :=
  IsLocalization.Away.lift_eq d (S := Localization.Away d) (g := (base hR x P).comp R.subtype)
    (base_unit hR hP x _ hx.1) a

theorem chartAmbient_fraction (hx : x ∈ domain I d) (z : Ring I d)
    {n : ℕ} {a : R} (e : algebraMap R _ d ^ n * z.val = algebraMap R _ a) :
    chartAmbient hR hP x hx z * base hR x P ↑(d ^ n : R) = base hR x P a := by
  have eq : algebraMap R (Ring I d) d ^ n * z = algebraMap R _ a := Subtype.ext e
  rw [Subring.coe_pow, map_pow, mul_comm, ← chartAmbient_base hR hP x hx,
    ← chartAmbient_base hR hP x hx, ← map_pow, ← map_mul, eq]

include hπ in
theorem chartAmbient_mem (hd : d ∈ I) (hx : x ∈ domain I d) (z : Ring I d) :
    chartAmbient hR hP x hx z ∈ (ambient hR hP x).range := by
  obtain ⟨n, a, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
  refine lift_fraction hR hP x hπ ?_ ?_ (chartAmbient_fraction hR hP x hx z e)
  · rw [Subring.coe_pow, map_pow]
    exact pow_ne_zero _ hx.1
  · rw [Subring.coe_pow, map_pow]
    have he : x.val.valuation d ^ n * value ⟨x, hx⟩ z.val = x.val.valuation a :=
      value_eq ⟨x, hx⟩ e
    rw [← he]
    exact (mul_le_mul' le_rfl (value_le_one hd ⟨x, hx⟩ z)).trans (by rw [mul_one])

/-- Evaluation of the algebraic blowup chart in the actual integral stalk. -/
def chartPlus (hd : d ∈ I) (hx : x ∈ domain I d) : Ring I d →+* PlusStalk hR hP x :=
  intoPlus (S := ↥(Ring I d)) hR hP x (chartAmbient hR hP x hx) (chartAmbient_mem hR hP x hπ hd hx)

theorem ambient_chartPlus (hd : d ∈ I) (hx : x ∈ domain I d) (z : Ring I d) :
    ambient hR hP x (chartPlus hR hP x hπ hd hx z) = chartAmbient hR hP x hx z :=
  (chartAmbient_mem hR hP x hπ hd hx z).choose_spec

theorem chartPlus_base (hd : d ∈ I) (hx : x ∈ domain I d) (a : R) :
    chartPlus hR hP x hπ hd hx (algebraMap R (Ring I d) a) = plusBase hR hP x hπ a := by
  apply ambient_injective hR hP x
  rw [ambient_chartPlus, ambient_plusBase, chartAmbient_base]

theorem chartPlus_natural (hd : d ∈ I) (hc : c ∈ J) (hx : x ∈ domain I d)
    (hy : x ∈ domain J c) (φ : Ring I d →ₐ[R] Ring J c) (z : Ring I d) :
    chartPlus hR hP x hπ hc hy (φ z) = chartPlus hR hP x hπ hd hx z := by
  apply ambient_injective hR hP x
  rw [ambient_chartPlus, ambient_chartPlus]
  obtain ⟨n, a, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
  have eq : algebraMap R (Ring I d) d ^ n * z = algebraMap R _ a := Subtype.ext e
  apply (base_unit hR hP x (d ^ n : R)
    (by rw [Subring.coe_pow, map_pow]; exact pow_ne_zero _ hx.1)).mul_left_inj.mp
  rw [chartAmbient_fraction hR hP x hx z e, Subring.coe_pow, map_pow, mul_comm,
    ← chartAmbient_base hR hP x hy d, ← map_pow, ← map_mul, ← φ.commutes,
    ← map_pow, ← map_mul, eq, φ.commutes, chartAmbient_base]

include hπ in
omit [IsTopologicalRing B] in
theorem three_chart {a b : R} (hb : x.val.valuation b ≠ 0)
    (ha : x.val.valuation a ≤ x.val.valuation b) :
    ∃ f : Fin 3 → R, Admissible f π ∧ f 0 = b ∧ f 1 = a ∧ x ∈ domain (ideal f) b := by
  obtain ⟨l, hl⟩ := small_power x hπ hb
  let f : Fin 3 → R := ![b, a, π ^ l]
  refine ⟨f, ⟨l, Ideal.subset_span ⟨2, rfl⟩⟩, rfl, rfl, (mem_domain_iff f x).mpr ⟨hb, ?_⟩⟩
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨le_rfl, ha, hl, fun i ↦ i.elim0⟩

theorem chart_surjective (ho : IsOpen (R : Set B)) (n : ℕ) (u : PlusStalk hR hP x) :
    ∃ f : Fin 3 → R, Admissible f π ∧ ∃ (hx : x ∈ domain (ideal f) (f 0))
      (z : Ring (ideal f) (f 0)), plusBase hR hP x hπ π ^ n ∣
        u - chartPlus hR hP x hπ (Ideal.subset_span (Set.mem_range_self _)) hx z := by
  obtain ⟨a, b, hb, e, he⟩ := approximate hR hP x ho hπ n (ambient hR hP x u)
  let v := u - plusBase hR hP x hπ π ^ n * e
  have hv : ambient hR hP x v * base hR x P b = base hR x P a := by
    unfold v; rw [map_sub, map_mul, map_pow, ambient_plusBase]
    exact he
  have ha : x.val.valuation a ≤ x.val.valuation b := by
    have h := ambient_mem hR hP x v
    rw [Valuation.mem_integer_iff] at h
    rw [← valuation_base_le hR hP x, ← hv, map_mul]
    exact (mul_le_mul' h le_rfl).trans (by rw [one_mul])
  obtain ⟨f, hf, rfl, rfl, hx⟩ := three_chart x hπ hb ha
  have hd : f 0 ∈ ideal f := Ideal.subset_span (Set.mem_range_self _)
  obtain ⟨z, hz⟩ := divides hd (a := f 1) (Ideal.subset_span (Set.mem_range_self _))
  refine ⟨f, hf, hx, z, e, sub_eq_iff_eq_add.mpr ?_⟩
  rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  change v = _
  apply ambient_injective hR hP x
  apply (base_unit hR hP x _ hb).mul_left_inj.mp
  rw [hv, ambient_chartPlus, mul_comm, ← chartAmbient_base hR hP x hx (f 0), ← map_mul,
    ← hz, chartAmbient_base]

/-- Every class in the stalk modulo a power of the pseudouniformizer
comes from a single affine chart on a three-generator admissible blowup. -/
theorem chart_mod_surjective (ho : IsOpen (R : Set B)) (n : ℕ)
    (u : PlusStalk hR hP x ⧸ Ideal.span {plusBase hR hP x hπ π ^ n}) :
    ∃ f : Fin 3 → R, Admissible f π ∧ ∃ (hx : x ∈ domain (ideal f) (f 0))
      (z : Ring (ideal f) (f 0)), u = Ideal.Quotient.mk _
        (chartPlus hR hP x hπ (Ideal.subset_span (Set.mem_range_self _)) hx z) := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨f, hf, hx, z, hz⟩ := chart_surjective hR hP x hπ ho n v
  exact ⟨f, hf, hx, z, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hz)⟩

theorem chart_dvd_le (hd : d ∈ I) (hx : x ∈ domain I d) (z : Ring I d)
    {n k : ℕ} {a : R} (e : algebraMap R _ d ^ k * z.val = algebraMap R _ a)
    (hz : plusBase hR hP x hπ π ^ n ∣ chartPlus hR hP x hπ hd hx z) :
    x.val.valuation a ≤ x.val.valuation ((π ^ n * d ^ k : R) : B) := by
  obtain ⟨v, hv⟩ := hz
  have h := ambient_mem hR hP x v
  rw [Valuation.mem_integer_iff] at h
  rw [← valuation_base_le hR hP x, ← chartAmbient_fraction hR hP x hx z e,
    ← ambient_chartPlus hR hP x hπ hd hx z, hv, map_mul (ambient hR hP x), map_pow,
    ambient_plusBase,
    Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, map_mul (base hR x P), map_pow, map_pow]
  rw [mul_comm (base hR x P π ^ n), mul_assoc, map_mul]
  exact (mul_le_mul' h le_rfl).trans (by rw [one_mul])

end Chart

section Product

variable {π : R} (hπ : IsPseudoUniformizer (π : B)) {I J : Ideal R} {d c : R}

omit [IsTopologicalRing B] [TopologicalSpace B] in
theorem regular_left (I J : Ideal R) (d c : R) :
    IsLeftRegular (algebraMap R (Ring (I * J) (d * c)) d) := by
  have h : IsRegular (algebraMap R (Ring (I * J) (d * c)) d *
      algebraMap R (Ring (I * J) (d * c)) c) := by
    rw [← map_mul]
    exact Ideal.isRegular_algebraMap_affineBlowup
  exact h.of_mul_left.left

/-- Restriction to the product chart, on the left factor. -/
def left (hd : d ∈ I) (hc : c ∈ J) :
    Ring I d →ₐ[R] Ring (I * J) (d * c) :=
  Ideal.affineBlowupLift I d (Localization.Away d)
    (Ideal.map_algebraMap_affineBlowup_mul_left J (Localization.Away (d * c)) hd hc).le
    (regular_left I J d c)

/-- Restriction to the product chart, on the right factor. -/
def right (hd : d ∈ I) (hc : c ∈ J) :
    Ring J c →ₐ[R] Ring (I * J) (d * c) := by
  rw [mul_comm I J, mul_comm d c]
  exact left hc hd

omit [IsTopologicalRing B] [TopologicalSpace B] in
theorem left_dvd (hd : d ∈ I) (hc : c ∈ J) (z : Ring I d)
    {k : ℕ} {a : R} (e : algebraMap R _ d ^ k * z.val = algebraMap R _ a)
    {w : R} (hw : c = w * d ^ k) (ha : a ∈ J) :
    algebraMap R (Ring (I * J) (d * c)) w ∣ left hd hc z := by
  obtain ⟨b, hb⟩ := divides hc ha
  have he : algebraMap R (Ring I d) d ^ k * z = algebraMap R _ a := Subtype.ext e
  refine ⟨right hd hc b, ?_⟩
  apply (regular_left I J d c).pow k
  dsimp only
  have he' := congrArg (left hd hc) he
  rw [map_mul, map_pow, (left hd hc).commutes, (left hd hc).commutes] at he'
  have h := congrArg (right hd hc) hb
  rw [map_mul, (right hd hc).commutes, (right hd hc).commutes] at h
  rw [he', h, congrArg (algebraMap R (Ring (I * J) (d * c))) hw,
    map_mul, map_pow, mul_comm (algebraMap _ _ w), mul_assoc]

/-- Kernel criterion modulo powers of the pseudouniformizer. An element
is divisible in the analytic integral stalk exactly when it becomes
divisible in a product chart through the point. -/
theorem chart_dvd_iff (hd : d ∈ I) (hx : x ∈ domain I d) (z : Ring I d) (n : ℕ) :
    plusBase hR hP x hπ π ^ n ∣ chartPlus hR hP x hπ hd hx z ↔
    ∃ f : Fin 3 → R, Admissible f π ∧ x ∈ domain (ideal f) (f 0) ∧
      algebraMap R (Ring (I * ideal f) (d * f 0)) π ^ n ∣
        left hd (show f 0 ∈ ideal f from Ideal.subset_span (Set.mem_range_self _)) z := by
  constructor
  · intro hz
    obtain ⟨k, a, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
    have h := chart_dvd_le hR hP x hπ hd hx z e hz
    have hb : x.val.valuation ((π ^ n * d ^ k : R) : B) ≠ 0 := by
      rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, map_mul, map_pow, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (hπ.isUnit.map x.val.valuation).ne_zero)
        (pow_ne_zero _ hx.1)
    obtain ⟨f, hf, h0, h1, hy⟩ := three_chart x hπ hb h
    refine ⟨f, hf, by rw [h0]; exact hy, ?_⟩
    rw [← map_pow]
    exact left_dvd hd _ z e h0 (Ideal.subset_span ⟨1, h1⟩)
  rintro ⟨f, hf, hy, hz⟩
  have hc : f 0 ∈ ideal f := Ideal.subset_span (Set.mem_range_self _)
  have hh : x ∈ domain (I * ideal f) (d * f 0) := by
    rw [domain_mul hd hc]
    exact ⟨hx, hy⟩
  have hd' := Ideal.mul_mem_mul hd hc
  have h := map_dvd (chartPlus hR hP x hπ hd' hh) hz
  rwa [map_pow, chartPlus_base, chartPlus_natural hR hP x hπ hd hd' hx hh] at h

end Product

section Local

variable {π : R} (hπ : IsPseudoUniformizer (π : B)) {I J : Ideal R} {d c : R}

/-- A chart function outside the center has an inverse at the integral stalk. -/
theorem chartPlus_unit (hd : d ∈ I) (hx : x ∈ domain I d)
    (z : (point hd ⟨x, hx⟩).asIdeal.primeCompl) :
    IsUnit (chartPlus hR hP x hπ hd hx z.val) := by
  obtain ⟨k, a, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.val.property
  have hz := z.property
  rw [Ideal.mem_primeCompl_iff, mem_point_iff hd _ z.val e, not_lt] at hz
  have hle : x.val.valuation ((d ^ k : R) : B) ≤ x.val.valuation a := by
    rw [Subring.coe_pow, map_pow]
    exact hz
  have h0 : x.val.valuation ((d ^ k : R) : B) ≠ 0 := by
    rw [Subring.coe_pow, map_pow]
    exact pow_ne_zero _ hx.1
  have ha := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) hle)
  have hu := base_unit hR hP x _ ha
  let w := base hR x P ↑(d ^ k : R) * ↑hu.unit⁻¹
  have hw : w * base hR x P a = base hR x P ↑(d ^ k : R) := by
    rw [mul_comm]
    unfold w
    rw [mul_left_comm, hu.mul_val_inv, mul_one]
  obtain ⟨y, hy⟩ := lift_fraction hR hP x hπ ha hle hw
  refine isUnit_iff_exists_inv.mpr ⟨y, ambient_injective hR hP x ?_⟩
  apply (base_unit hR hP x _ h0).mul_left_inj.mp
  rw [map_mul, map_one, hy, ambient_chartPlus, mul_right_comm,
    chartAmbient_fraction hR hP x hx z.val e,
    mul_comm, hw, one_mul]

abbrev Local (hd : d ∈ I) (hx : x ∈ domain I d) :=
  Localization.AtPrime (point hd ⟨x, hx⟩).asIdeal

/-- Evaluation on the full local ring of the algebraic chart. -/
def localPlus (hd : d ∈ I) (hx : x ∈ domain I d) :
    Local x hd hx →+* PlusStalk hR hP x :=
  IsLocalization.lift (M := (point hd ⟨x, hx⟩).asIdeal.primeCompl)
    (chartPlus_unit hR hP x hπ hd hx)

theorem localPlus_chart (hd : d ∈ I) (hx : x ∈ domain I d) (z : Ring I d) :
    localPlus hR hP x hπ hd hx (algebraMap (Ring I d) (Local x hd hx) z) =
      chartPlus hR hP x hπ hd hx z :=
  IsLocalization.lift_eq (chartPlus_unit hR hP x hπ hd hx) z

def localMap (hd : d ∈ I) (hc : c ∈ J) (hx : x ∈ domain I d) (hy : x ∈ domain J c)
    (φ : Ring I d →ₐ[R] Ring J c) : Local x hd hx →+* Local x hc hy :=
  Localization.localRingHom _ _ φ.toRingHom
    (congrArg PrimeSpectrum.asIdeal (compatible hd hc φ hx hy).symm)

omit [IsTopologicalRing B] in
theorem localMap_chart (hd : d ∈ I) (hc : c ∈ J) (hx : x ∈ domain I d) (hy : x ∈ domain J c)
    (φ : Ring I d →ₐ[R] Ring J c) (z : Ring I d) :
    localMap x hd hc hx hy φ (algebraMap (Ring I d) (Local x hd hx) z) =
      algebraMap (Ring J c) (Local x hc hy) (φ z) :=
  Localization.localRingHom_to_map _ _ _ _ z

theorem localPlus_natural (hd : d ∈ I) (hc : c ∈ J) (hx : x ∈ domain I d)
    (hy : x ∈ domain J c) (φ : Ring I d →ₐ[R] Ring J c) :
    (localPlus hR hP x hπ hc hy).comp (localMap x hd hc hx hy φ) =
      localPlus hR hP x hπ hd hx := by
  apply IsLocalization.ringHom_ext (point hd ⟨x, hx⟩).asIdeal.primeCompl
  apply RingHom.ext
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, localMap_chart,
    localPlus_chart, localPlus_chart, chartPlus_natural hR hP x hπ hd hc hx hy]

def localBase (hd : d ∈ I) (hx : x ∈ domain I d) : R →+* Local x hd hx :=
  (algebraMap (Ring I d) (Local x hd hx)).comp (algebraMap R (Ring I d))

theorem localPlus_base (hd : d ∈ I) (hx : x ∈ domain I d) (a : R) :
    localPlus hR hP x hπ hd hx (localBase x hd hx a) = plusBase hR hP x hπ a := by
  rw [localBase, RingHom.comp_apply, localPlus_chart, chartPlus_base]

/-- A local algebraic fraction is divisible by a power of π in the integral
stalk iff it becomes divisible on a product refinement through the center. -/
theorem local_dvd_iff (hd : d ∈ I) (hx : x ∈ domain I d) (z : Local x hd hx) (n : ℕ) :
    plusBase hR hP x hπ π ^ n ∣ localPlus hR hP x hπ hd hx z ↔
      ∃ f : Fin 3 → R, Admissible f π ∧
        ∃ hy : x ∈ domain (I * ideal f) (d * f 0),
          let hc : f 0 ∈ ideal f := Ideal.subset_span (Set.mem_range_self _)
          localBase x (Ideal.mul_mem_mul hd hc) hy π ^ n ∣
            localMap x hd (Ideal.mul_mem_mul hd hc) hx hy (left hd hc) z := by
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (point hd ⟨x, hx⟩).asIdeal.primeCompl z
    change z * algebraMap (Ring I d) (Local x hd hx) b.val = algebraMap _ _ a at he
    have ha : plusBase hR hP x hπ π ^ n ∣ chartPlus hR hP x hπ hd hx a := by
      rw [← localPlus_chart, ← he, map_mul]
      exact dvd_mul_of_dvd_left hz _
    obtain ⟨f, hf, hy, hf'⟩ := (chart_dvd_iff hR hP x hπ hd hx a n).mp ha
    have hc : f 0 ∈ ideal f := Ideal.subset_span (Set.mem_range_self _)
    have hh : x ∈ domain (I * ideal f) (d * f 0) := by
      rw [domain_mul hd hc]
      exact ⟨hx, hy⟩
    refine ⟨f, hf, hh, ?_⟩
    let ψ := localMap x hd (Ideal.mul_mem_mul hd hc) hx hh (left hd hc)
    apply ((IsLocalization.map_units (Local x hd hx) b).map ψ).dvd_mul_right.mp
    change _ ∣ ψ z * ψ _
    rw [← map_mul, he]
    unfold ψ localBase
    rw [localMap_chart, RingHom.comp_apply, ← map_pow]
    exact map_dvd _ hf'
  rintro ⟨f, hf, hy, hz⟩
  have hc : f 0 ∈ ideal f := Ideal.subset_span (Set.mem_range_self _)
  have hd' := Ideal.mul_mem_mul hd hc
  have hh := map_dvd (localPlus hR hP x hπ hd' hy) hz
  rwa [map_pow, localPlus_base,
    ← RingHom.comp_apply, localPlus_natural hR hP x hπ hd hd' hx hy] at hh

/-- Every residue class is represented on a local ring at some center. -/
theorem local_mod_surjective (ho : IsOpen (R : Set B)) (n : ℕ)
    (u : PlusStalk hR hP x ⧸ Ideal.span {plusBase hR hP x hπ π ^ n}) :
    ∃ f : Fin 3 → R, Admissible f π ∧
      ∃ (hx : x ∈ domain (ideal f) (f 0))
        (z : Local x (show f 0 ∈ ideal f from Ideal.subset_span (Set.mem_range_self _)) hx),
        u = Ideal.Quotient.mk _
          (localPlus hR hP x hπ (Ideal.subset_span (Set.mem_range_self _)) hx z) := by
  obtain ⟨f, hf, hx, z, hz⟩ := chart_mod_surjective hR hP x hπ ho n u
  refine ⟨f, hf, hx, algebraMap (Ring (ideal f) (f 0)) _ z, ?_⟩
  rwa [localPlus_chart]

end Local

end ScottishThirtyNine.Charts.Center
end
