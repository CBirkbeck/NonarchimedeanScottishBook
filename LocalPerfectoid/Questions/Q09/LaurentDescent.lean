module

public import LocalPerfectoid.Questions.Q30.ThirtyFlat
public import LocalPerfectoid.Questions.Q09.BranchQuotient
public import TauCeti.RingTheory.Huber.LocalizationTopology.Quotient
public import TauCeti.RingTheory.Huber.OpenMapping
import TauCeti.Topology.LiftTendstoCofinite
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Finsupp.Encodable
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
public import TauCeti.RingTheory.Huber.Prod
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete

/-!
# Binary descent of graph equations for Problem 9

Along a strict binary cut, one can glue small representatives modulo a principal
relation. Correct a pair by a multiple of the relation, lifting its divided
difference via the open difference map. This preserves strictness without any
flatness hypothesis. The induced embedding into the two side quotients descends
uniformity.

For complete Tate rings an algebraic cut of continuous maps is strict by open
mapping. A strict cut lifts to restricted series by lifting null families of
coefficients. Applying the principal step there gives descent for one more graph
equation, with complete separated quotients ready for the next step.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Laurent

open TauCeti.Huber Topology Filter ScottishThirty.Patching

section Topological

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

def delta (p : B →+* D) (q : C →+* D) (z : B × C) := p z.1 - q z.2

/-- Strict exactness of an augmented binary Čech complex. -/
structure StrictCut (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D)
    : Prop extends Cut l r p q where
  cp : Continuous p
  cq : Continuous q
  diagonal : IsClosedEmbedding (l.prod r)
  open_diff : IsOpenMap (delta p q)

theorem StrictCut.cl (H : StrictCut l r p q) : Continuous l :=
  continuous_fst.comp H.diagonal.continuous

theorem StrictCut.cr (H : StrictCut l r p q) : Continuous r :=
  continuous_snd.comp H.diagonal.continuous

theorem StrictCut.closed_mul (H : StrictCut l r p q) (g : A)
    (hB : IsClosedEmbedding (fun x => l g * x))
    (hC : IsClosedEmbedding (fun x => r g * x)) :
    IsClosedEmbedding (fun x => g * x) := by
  apply H.diagonal.of_comp_iff.mp
  convert (hB.prodMap hC).comp H.diagonal using 1
  funext x
  exact Prod.ext (map_mul l _ _) (map_mul r _ _)

omit [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] in
theorem range_diag (H : Cut l r p q) : Set.range (l.prod r) = {z : B × C | p z.1 = q z.2} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact H.comm x
  intro h
  obtain ⟨x, hx, hy⟩ := H.glue _ _ h
  exact ⟨x, Prod.ext hx hy⟩

omit [TopologicalSpace A] in
theorem closed_diag [T2Space D] (H : Cut l r p q) (hp : Continuous p) (hq : Continuous q) :
    IsClosed (Set.range (l.prod r)) := by
  rw [range_diag H]
  exact isClosed_eq (hp.comp continuous_fst) (hq.comp continuous_snd)

variable [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]

/-- A Tate ring carrying the induced topology of a uniform ring is uniform. -/
theorem uniform_of_inducing [IsTateRing A] [IsUniform B] (f : A →+* B)
    (hf : IsInducing f) : IsUniform A := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  rw [isUniform_iff, TauCeti.Huber.isBounded_iff]
  intro U hU
  rw [hf.nhds_eq_comap, map_zero] at hU
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hU
  obtain ⟨V, hV, hv⟩ := TauCeti.Huber.isBounded_iff.mp (IsUniform.isBounded_setOf_isPowerBounded (A := B)) W hW
  refine ⟨f ⁻¹' V, hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hV), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  apply hw
  rw [Set.mem_preimage, map_mul]
  exact hv (Set.mul_mem_mul hx (IsPowerBounded.map_of_isPseudoUniformizer hπ
    hf.continuous.continuousAt hy))

omit [IsTopologicalRing D] in
theorem StrictCut.uniform [IsTateRing A] [IsUniform B] [IsUniform C]
    (H : StrictCut l r p q) : IsUniform A := uniform_of_inducing _ H.diagonal.isInducing

/-- The actual principal quotient, with its quotient ring topology. -/
abbrev Mod (g : A) := A ⧸ Ideal.span {g}

abbrev π (g : A) : A →+* Mod g := Ideal.Quotient.mk _

def descend (l : A →+* B) {g : A} {h : B} (e : l g = h) : Mod g →+* Mod h :=
  Ideal.Quotient.lift _ ((π h).comp l) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [RingHom.comp_apply, map_mul l, e, map_mul, (modulo_mk h).kill, zero_mul]

omit [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B] in
@[simp] theorem descend_π (l : A →+* B) {g : A} {h : B} (e : l g = h) (x : A) :
    descend l e (π g x) = π h (l x) := rfl

theorem continuous_descend (hl : Continuous l) {g : A} {h : B} (e : l g = h) :
    Continuous (descend l e) :=
  (QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr
    ((QuotientRing.isOpenQuotientMap_mk _).continuous.comp hl)

omit [IsTopologicalRing A] in
theorem closed_span {g : A} (h : IsClosedEmbedding (fun x => g * x)) :
    IsClosed (Ideal.span {g} : Set A) := by
  rw [show (Ideal.span {g} : Set A) = Set.range (fun x => g * x) by
    ext y
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm]
  exact h.isClosed_range

def left (l : A →+* B) (g : A) := descend l (show l g = l g from rfl)

def right (H : StrictCut l r p q) (g : A) := descend q (H.comm g).symm

omit [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D] in
theorem StrictCut.quotient_cut (H : StrictCut l r p q) (g : A)
    (hD : IsClosedEmbedding (fun x => p (l g) * x)) :
    Cut (left l g) (left r g) (left p (l g)) (right H g) :=
  H.toCut.modulo g hD.injective (modulo_mk g) (modulo_mk (l g)) (modulo_mk (r g))
    (modulo_mk (p (l g))) _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- A small pair which agrees modulo g can be corrected to a nearby agreeing pair.
Lift its difference after division by g and subtract that lift times g. -/
theorem StrictCut.inducing (H : StrictCut l r p q) (g : A)
    (hD : IsClosedEmbedding (fun x => p (l g) * x)) :
    IsInducing ((left l g).prod (left r g)) := by
  let f := l.prod r
  let F := (left l g).prod (left r g)
  let G := Prod.map (π (l g)) (π (r g))
  let M := fun z : B × C => (l g * z.1, r g * z.2)
  have hF : Continuous F :=
    (continuous_descend H.cl rfl).prodMk (continuous_descend H.cr rfl)
  have hG : IsOpenMap G :=
    (QuotientRing.isOpenMap_coe _).prodMap (QuotientRing.isOpenMap_coe _)
  have hM : Continuous M :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hd : Continuous (delta p q) := (H.cp.comp continuous_fst).sub (H.cq.comp continuous_snd)
  apply isInducing_iff_nhds.mpr
  intro a
  obtain ⟨x, rfl⟩ := (modulo_mk g).onto a
  apply le_antisymm (hF.tendsto _).le_comap
  intro U hU
  have hx : π g ⁻¹' U ∈ 𝓝 x := (QuotientRing.isOpenQuotientMap_mk _).continuous.continuousAt hU
  rw [H.diagonal.isInducing.nhds_eq_comap] at hx
  obtain ⟨V, hV, hv⟩ := mem_comap.mp hx
  have hsub : {z : (B × C) × (B × C) | z.1 - M z.2 ∈ V} ∈ 𝓝 (f x, (0 : B × C)) := by
    apply (continuous_fst.sub (hM.comp continuous_snd)).continuousAt.preimage_mem_nhds
    simpa [M, f] using hV
  obtain ⟨W, hW, L, hL, hh⟩ := mem_nhds_prod_iff.mp hsub
  have hL' : delta p q '' L ∈ 𝓝 (0 : D) := by
    simpa [delta] using H.open_diff.image_mem_nhds hL
  rw [hD.isInducing.nhds_eq_comap, mul_zero] at hL'
  obtain ⟨T, hT, ht⟩ := mem_comap.mp hL'
  have hT' : delta p q ⁻¹' T ∈ 𝓝 (f x) := hd.continuousAt.preimage_mem_nhds (by
    change T ∈ 𝓝 (p (l x) - q (r x))
    rwa [H.comm, sub_self])
  apply mem_comap.mpr
  refine ⟨_, hG.image_mem_nhds (inter_mem hW hT'), ?_⟩
  rintro y ⟨z, ⟨hz, hz'⟩, hz''⟩
  have hz0 : π (p (l g)) (delta p q z) = 0 := by
    have hc := (H.quotient_cut g hD).comm y
    change left p (l g) (F y).1 = right H g (F y).2 at hc
    change G z = F y at hz''
    rw [← hz''] at hc
    rw [delta, map_sub]
    exact sub_eq_zero.mpr hc
  obtain ⟨d, hd⟩ := (modulo_mk _).ker _ |>.mp hz0
  have hd' : p (l g) * d ∈ T := hd ▸ (show delta p q z ∈ T from hz')
  obtain ⟨w, hw, hw'⟩ := ht hd'
  have he : p (z - M w).1 = q (z - M w).2 := by
    change p (z.1 - l g * w.1) = q (z.2 - r g * w.2)
    rw [map_sub, map_sub, map_mul, map_mul, ← H.comm]
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    rw [← mul_sub]
    exact hd.trans (congrArg (fun x => p (l g) * x) hw'.symm)
  obtain ⟨a, ha, ha'⟩ := H.glue _ _ he
  have ha'' : f a = z - M w := Prod.ext ha ha'
  have hyp : π g a = y := by
    have hGz : G (f a) = G z := by
      rw [ha'']
      apply Prod.ext
      · change π (l g) (z.1 - l g * w.1) = π (l g) z.1
        rw [map_sub, map_mul, (modulo_mk _).kill, zero_mul, sub_zero]
      · change π (r g) (z.2 - r g * w.2) = π (r g) z.2
        rw [map_sub, map_mul, (modulo_mk _).kill, zero_mul, sub_zero]
    exact (H.quotient_cut g hD).sep _ _ (congrArg Prod.fst (hGz.trans hz''))
      (congrArg Prod.snd (hGz.trans hz''))
  rw [← hyp]
  apply hv
  change f a ∈ V
  rw [ha'']
  exact hh (Set.mk_mem_prod hz hw)

/-- Exactness remains strict after taking principal quotients. It is enough to
know regularity and the strict closed embedding on the overlap. -/
theorem StrictCut.modulo [T2Space D] (H : StrictCut l r p q) (g : A)
    (hD : IsClosedEmbedding (fun x => p (l g) * x)) :
    StrictCut (left l g) (left r g) (left p (l g)) (right H g) where
  toCut := H.quotient_cut g hD
  cp := continuous_descend H.cp rfl
  cq := continuous_descend H.cq (H.comm g).symm
  diagonal := by
    have hc := H.quotient_cut g hD
    have := closed_span hD
    exact ⟨⟨H.inducing g hD, fun _ _ e => hc.sep _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)⟩,
      closed_diag hc (continuous_descend H.cp rfl) (continuous_descend H.cq (H.comm g).symm)⟩
  open_diff := by
    have hB := QuotientRing.isOpenQuotientMap_mk (Ideal.span {l g})
    have hC := QuotientRing.isOpenQuotientMap_mk (Ideal.span {r g})
    apply IsOpenMap.of_comp (hB.prodMap hC).continuous (hB.prodMap hC).surjective
    convert (QuotientRing.isOpenMap_coe (Ideal.span {p (l g)})).comp H.open_diff using 1
    funext z
    exact (map_sub (π (p (l g))) (p z.1) (q z.2)).symm

/-- Binary descent for a single equation. There is no uniformity assumption on
the overlap quotient. -/
theorem StrictCut.step [T2Space D] [IsTateRing A] (H : StrictCut l r p q) (g : A)
    (hB : IsClosedEmbedding (fun x => l g * x))
    (hC : IsClosedEmbedding (fun x => r g * x))
    (hD : IsClosedEmbedding (fun x => p (l g) * x))
    (uB : IsUniform (Mod (l g))) (uC : IsUniform (Mod (r g))) :
    IsClosedEmbedding (fun x => g * x) ∧ IsUniform (Mod g) ∧
      StrictCut (left l g) (left r g) (left p (l g)) (right H g) :=
  ⟨H.closed_mul g hB hC, (H.modulo g hD).uniform, H.modulo g hD⟩

end Topological

section Complete

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

private theorem metrizable [T0Space A] : TopologicalSpace.IsCompletelyMetrizableSpace A := by
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

/-- The two arrows of a continuous algebraic cut are automatically strict over
complete Hausdorff Tate rings. -/
theorem strict_of_complete (H : Cut l r p q) (hl : Continuous l) (hr : Continuous r)
    (hp : Continuous p) (hq : Continuous q) : StrictCut l r p q := by
  have := metrizable (A := B)
  have := metrizable (A := C)
  have := metrizable (A := D)
  refine ⟨H, hp, hq, ?_, ?_⟩
  · let := (l.prod r).toAlgebra
    have : ContinuousConstSMul A (B × C) := ⟨fun a => continuous_const.mul continuous_id⟩
    let F := Algebra.linearMap A (B × C)
    have he : (F : A → B × C) = l.prod r := rfl
    have hc : Continuous F := hl.prodMk hr
    have hcl := closed_diag H hp hq
    refine ⟨isEmbedding_iff_isStrictMap_injective.mpr ⟨?_, ?_⟩, hcl⟩
    · rw [← he]
      exact F.isStrictMap_of_isClosed_range_of_isTateRing hc.continuousAt hcl
    · exact fun _ _ e => H.sep _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  · let := l.toAlgebra
    let := r.toAlgebra
    let := (p.comp l).toAlgebra
    have : ContinuousSMul A B := ⟨(hl.comp continuous_fst).mul continuous_snd⟩
    have : ContinuousSMul A C := ⟨(hr.comp continuous_fst).mul continuous_snd⟩
    have : ContinuousConstSMul A D := ⟨fun a => continuous_const.mul continuous_id⟩
    let G : (B × C) →ₗ[A] D :=
      { toFun := delta p q
        map_add' := by
          intro x y
          simp [delta]
          abel
        map_smul' := by
          intro a z
          change p (l a * z.1) - q (r a * z.2) = p (l a) * (p z.1 - q z.2)
          rw [map_mul, map_mul, H.comm, mul_sub] }
    have hc : Continuous G := (hp.comp continuous_fst).sub (hq.comp continuous_snd)
    apply G.isOpenMap_of_isTateRing _ hc.continuousAt
    intro d
    obtain ⟨b,c,hbc⟩ := H.diff d
    exact ⟨(b,c),hbc⟩

end Complete
section Series

/-- Tau Ceti's restricted series with their trivial-weight topology. -/
abbrev Series (n : ℕ) (A : Type) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] :=
  ↥(weightedRestrictedSubring (fun _ : Fin n => ({1} : Set A)) isWeightFamily_one_weight)

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [NonarchimedeanRing A] [NonarchimedeanRing B] [NonarchimedeanRing C] [NonarchimedeanRing D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D} {n : ℕ}

abbrev res (n : ℕ) {f : A →+* B} (hf : Continuous f) : Series n A →+* Series n B :=
  weightedMap hf isWeightFamily_one_weight isWeightFamily_one_weight (fun _ => by simp)

theorem res_cont (n : ℕ) {f : A →+* B} (hf : Continuous f) : Continuous (res n hf) :=
  continuous_weightedMap _ _ _ _

def entry (x : Series n A) (i : Fin n →₀ ℕ) : A := MvPowerSeries.coeff i x.val

theorem ext {x y : Series n A} (h : ∀ i, entry x i = entry y i) : x = y :=
  Subtype.ext (MvPowerSeries.ext h)

theorem null (x : Series n A) : Tendsto (entry x) cofinite (𝓝 0) :=
  isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp x.property)

def ofCoeff (v : (Fin n →₀ ℕ) → A) (hv : Tendsto v cofinite (𝓝 0)) : Series n A :=
  ⟨(show MvPowerSeries (Fin n) A from v),
    mem_weightedRestrictedSubring.mpr (isWeightedRestricted_one_weight_iff.mpr hv)⟩

theorem entry_sub (x y : Series n A) (i : Fin n →₀ ℕ) :
    entry (x - y) i = entry x i - entry y i :=
  map_sub (MvPowerSeries.coeff i) x.val y.val

@[simp] theorem entry_res {f : A →+* B} (hf : Continuous f) (x : Series n A)
    (i : Fin n →₀ ℕ) : entry (res n hf x) i = f (entry x i) := by
  rw [entry, res, coe_weightedMap, MvPowerSeries.coeff_map]
  rfl

@[simp] theorem entry_ofCoeff (v : (Fin n →₀ ℕ) → A) (hv : Tendsto v cofinite (𝓝 0))
    (i : Fin n →₀ ℕ) : entry (ofCoeff v hv) i = v i := rfl

/-- Adjoining finitely many Tate variables preserves exactness. Openness of the
difference gives simultaneous small lifts, without a coefficient field or a norm. -/
theorem StrictCut.series_cut [(𝓝 (0 : B × C)).IsCountablyGenerated]
    (H : StrictCut l r p q) (n : ℕ) :
    Cut (res n H.cl) (res n H.cr) (res n H.cp) (res n H.cq) where
  comm x := ext fun i => by simp only [entry_res, H.comm]
  sep x y hx hy := ext fun i => H.sep (entry x i) (entry y i)
    (by simpa only [entry_res] using congrArg (fun z => entry z i) hx)
    (by simpa only [entry_res] using congrArg (fun z => entry z i) hy)
  glue b c h := by
    choose v hv hv' using fun i => H.glue (entry b i) (entry c i)
      (by simpa only [entry_res] using congrArg (fun z => entry z i) h)
    have ht : Tendsto v cofinite (𝓝 0) := by
      apply H.diagonal.isInducing.tendsto_nhds_iff.mpr
      rw [map_zero, show (l.prod r) ∘ v = fun i => (entry b i, entry c i)
        from funext fun i => Prod.ext (hv i) (hv' i)]
      exact (null b).prodMk_nhds (null c)
    exact ⟨ofCoeff v ht, ext fun i => by simpa using hv i, ext fun i => by simpa using hv' i⟩
  diff d := by
    have ho : 𝓝 (0 : D) ≤ Filter.map (delta p q) (𝓝 0) := by
      have h := H.open_diff.nhds_le (0 : B × C)
      rwa [show delta p q 0 = 0 by simp [delta]] at h
    have hs (d : D) : d ∈ Set.range (delta p q) := by
      obtain ⟨b,c,h⟩ := H.diff d
      exact ⟨(b,c), h⟩
    obtain ⟨w,hw,ht⟩ := TauCeti.exists_lift_tendsto_cofinite_nhds (delta p q) ho (entry d)
      (fun _ => hs _) (null d)
    refine ⟨ofCoeff (fun i => (w i).1) ((continuous_fst.tendsto (0 : B × C)).comp ht),
      ofCoeff (fun i => (w i).2) ((continuous_snd.tendsto (0 : B × C)).comp ht),
      ext fun i => ?_⟩
    rw [entry_sub, entry_res, entry_res, entry_ofCoeff, entry_ofCoeff]
    exact hw i

end Series

section SeriesStrict

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- Strictness persists on the restricted series. -/
theorem StrictCut.series (H : StrictCut l r p q) (n : ℕ) :
    StrictCut (res n H.cl) (res n H.cr) (res n H.cp) (res n H.cq) :=
  strict_of_complete (H.series_cut n) (res_cont n H.cl) (res_cont n H.cr)
    (res_cont n H.cp) (res_cont n H.cq)

/-- One step of binary Laurent descent for graph equations. -/
theorem StrictCut.graph (H : StrictCut l r p q) (n : ℕ) (g : Series n A)
    (hB : IsClosedEmbedding (fun x => res n H.cl g * x))
    (hC : IsClosedEmbedding (fun x => res n H.cr g * x))
    (hD : IsClosedEmbedding (fun x => res n H.cp (res n H.cl g) * x))
    (uB : IsUniform (Mod (res n H.cl g))) (uC : IsUniform (Mod (res n H.cr g))) :
    IsClosedEmbedding (fun x => g * x) ∧ IsUniform (Mod g) ∧
      StrictCut (left (res n H.cl) g) (left (res n H.cr) g)
        (left (res n H.cp) (res n H.cl g)) (right (H.series n) g) :=
  (H.series n).step g hB hC hD uB uC

end SeriesStrict
section Completion

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]

/-- A strict principal quotient is complete and separated in its canonical
additive uniformity, so it can be used again in the next graph step. -/
theorem complete_mod {g : A} (h : IsClosedEmbedding (fun x => g * x)) :
    @CompleteSpace (Mod g) (IsTopologicalAddGroup.rightUniformSpace _) ∧ T2Space (Mod g) := by
  have := closed_span h
  exact ⟨QuotientAddGroup.completeSpace_right A (Ideal.span {g}).toAddSubgroup, inferInstance⟩

end Completion
section Branch

open Polynomial

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

omit [CompleteSpace A] [CompleteSpace B] [IsUniformAddGroup A] [IsUniformAddGroup B]
    [T0Space B] in
theorem res_linear (hl : Continuous l) (a : A) :
    res 1 hl (Branch.toDisc (X - Polynomial.C a)) =
      Branch.toDisc (X - Polynomial.C (l a)) := by
  simp [res, Branch.toDisc]

omit [CompleteSpace A] [IsUniformAddGroup A] in
theorem relation_eq (a : A) :
    rationalRelationIdeal (fun _ : Fin 1 => a) 1 = Branch.relation a := by
  rw [rationalRelationIdeal_def, Set.range_eq_singleton_iff.mpr
    (fun i => show _ = weightedC _ isWeightFamily_one_weight a -
      weightedC _ isWeightFamily_one_weight 1 * weightedX _ isWeightFamily_one_weight (0 : Fin 1)
      from by rw [Subsingleton.elim i (0 : Fin 1)])]
  simp [Branch.relation, Branch.toDisc]
  rw [← neg_sub, Ideal.span_singleton_neg]

/-- The algebraic quotient of the disc is the actual completed rational ring,
once the relation has closed image. -/
theorem uniform_completion (a : A) (h : IsClosedEmbedding
    (fun f : Branch.Disc A => Branch.toDisc (X - Polynomial.C a) * f))
    (hu : IsUniform (Branch.Cut a)) (P : PairOfDefinition A) (T : Set A)
    (ha : a ∈ T) (hT : ∀ t ∈ T, t = 1 ∨ t = a)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away (1 : A) S] :
    let d := P.hasDenominatorPower_denom_one T S
    letI := P.locUniformSpace T 1 S d
    letI := P.isUniformAddGroup_locUniformSpace T 1 S d
    letI := P.isTopologicalRing_locUniformSpace T 1 S d
    IsUniform (UniformSpace.Completion S) := by
  let d := P.hasDenominatorPower_denom_one T S
  let _ := P.locUniformSpace T 1 S d
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S d
  have _ := P.isTopologicalRing_locUniformSpace T 1 S d
  let t : Fin 1 → A := fun _ => a
  have hsplit : ∀ z ∈ T, z = 1 ∨ z ∈ Set.range t :=
    fun z hz => (hT z hz).imp_right fun e => ⟨0, e.symm⟩
  have hs : Ideal.span (insert (1 : A) T) = ⊤ := (Ideal.eq_top_iff_one _).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have hc : IsClosed (rationalRelationIdeal t 1 : Set (Series 1 A)) := by
    rw [show rationalRelationIdeal t 1 = _ from relation_eq a]
    exact closed_span h
  have : IsUniform (Series 1 A ⧸ rationalRelationIdeal t 1) := by
    rw [show rationalRelationIdeal t 1 = _ from relation_eq a]
    exact hu
  exact IsUniform.of_ringEquiv
    (P.rationalQuotientRingEquiv T 1 S d t (fun _ => ha) hsplit hs hc)
    (P.continuous_rationalQuotientRingEquiv T 1 S d t (fun _ => ha) hsplit hs hc)
    (P.continuous_rationalQuotientRingEquiv_symm T 1 S d t (fun _ => ha) hsplit hs hc)

variable [IsUniform B] [IsUniform C] [IsUniform D]

/-- Two unrelated primitive presentations on the sides suffice. No global
polynomial over A is required, and the overlap inherits the left presentation. -/
theorem StrictCut.branch (H : StrictCut l r p q) (a : A)
    (hB : ∃ (P : B[X]) (k : ℕ), (∀ i, IsPowerBounded (P.coeff i)) ∧ P.coeff k = 1 ∧
      P.eval (l a) = 0 ∧ IsUnit (P.derivative.eval (l a)))
    (hC : ∃ (Q : C[X]) (j : ℕ), (∀ i, IsPowerBounded (Q.coeff i)) ∧ Q.coeff j = 1 ∧
      Q.eval (r a) = 0 ∧ IsUnit (Q.derivative.eval (r a))) :
    IsClosedEmbedding (fun f : Branch.Disc A => Branch.toDisc (X - Polynomial.C a) * f) ∧
      IsUniform (Branch.Cut a) := by
  obtain ⟨P,k,hP,hk,he,hu⟩ := hB
  obtain ⟨Q,j,hQ,hj,he',hu'⟩ := hC
  obtain ⟨cB,uB⟩ := Branch.branch_cut P hP hk _ he hu
  obtain ⟨cC,uC⟩ := Branch.branch_cut Q hQ hj _ he' hu'
  have cD := Branch.closed_linear (P.map p)
    (fun i => by
      rw [coeff_map]
      obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
      exact IsPowerBounded.map_of_isPseudoUniformizer hπ H.cp.continuousAt (hP i))
    (k := k) (by rw [coeff_map,hk,map_one]) (p (l a))
    (by rw [eval_map_apply, he, map_zero])
  have h := H.graph 1 (Branch.toDisc (X - Polynomial.C a))
    (by rw [res_linear]; exact cB) (by rw [res_linear]; exact cC)
    (by rw [res_linear, res_linear]; exact cD)
    (by rw [res_linear]; exact uB) (by rw [res_linear]; exact uC)
  exact ⟨h.1,h.2.1⟩

end Branch
end ScottishNine.Laurent
end
