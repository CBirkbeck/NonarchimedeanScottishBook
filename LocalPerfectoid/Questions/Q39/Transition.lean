module
public import LocalPerfectoid.Questions.Q39.SpecialFibre
public import LocalPerfectoid.Questions.Q39.GermMap
public import LocalPerfectoid.Questions.Q39.ModelSheaf

/-! # Transition maps of the model sheaves

The map on local rings before reduction is determined by the scalars.
Existence is checked in a product chart. Uniqueness gives the cocycle law
on the reductions and therefore on the induced sheaf maps.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.ValuationSpectrum
open ScottishThirtyNine.Continuity ScottishThirtyNine.Inverse
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R}
  {i j k : Model π}

/-- Uniqueness on an affine chart when its denominator is regular in the target. -/
theorem chart_unique {T : Type*} [CommRing T] (ρ : R →+* T) (d : i.I)
    (hr : IsRegular (ρ d.val)) (f g : C d →+* T)
    (hf : ∀ a, f (algebraMap R (C d) a) = ρ a)
    (hg : ∀ a, g (algebraMap R (C d) a) = ρ a) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨m, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup d.property z
  have h := congrArg f he
  have h' := congrArg g he
  rw [map_mul, map_pow, hf, hf] at h
  rw [map_mul, map_pow, hg, hg] at h'
  exact (hr.pow m).left (h.trans h'.symm)

/-- Maps on the actual local ring are determined by R, provided that
the pivot stays regular. -/
theorem at_unique {T : Type*} [CommRing T] (x : Fibre i) (ρ : R →+* T)
    (hr : IsRegular (ρ x.pivot.val)) (f g : At x →+* T)
    (hf : ∀ a, f (x.scalar a) = ρ a) (hg : ∀ a, g (x.scalar a) = ρ a) : f = g := by
  apply IsLocalization.ringHom_ext x.prime.asIdeal.primeCompl
  exact chart_unique ρ x.pivot hr _ _ hf hg

section Reduction

variable {x : Fibre i} {y : Fibre j} (n : ℕ)

/-- Reduction of an R-compatible map of local rings. -/
def reduceAt (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a) :
    Residue n x →+* Residue n y :=
  Ideal.quotientMap (Ideal.span {y.scalar π ^ n}) f
    (I := Ideal.span {x.scalar π ^ n}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, hf]
      exact Ideal.subset_span (Set.mem_singleton _))

theorem reduceAt_quotient (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a)
    (z : At x) :
    reduceAt n f hf (quotient n x z) = quotient n y (f z) := rfl

end Reduction

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B))

/-- On a product chart, contraction of a principal open agrees with
evaluation under the algebra map. -/
theorem product_principal (d : i.I) (e : j.I) (y : Fibre (i * j))
    (hy : (y.coord (Model.pair d e)).isSome) (z : C d)
    (hz : transition hπ ho (Model.le_left i j) y ∈ principal d z) :
    y ∈ principal (Model.pair d e) (productChartMap d e z) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hy
  let p : Special (i := i * j) (Model.pair d e) := ⟨q, y.special _ _ hq⟩
  have he : y = includeChart hπ ho (Model.pair d e) p :=
    ext_of_coord hq (coord_includeChart ..)
  rw [he] at hz
  have h' := not_mem hz (transition_product hπ ho d e p)
  exact ⟨q, hq, h'⟩

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem product_regular (d : i.I) (e : j.I) (y : Fibre (i * j))
    (hy : (y.coord (Model.pair d e)).isSome) : IsRegular (y.scalar d.val) := by
  have hr := active_regular hy
  change IsRegular (y.scalar (d.val * e.val)) at hr
  rw [map_mul] at hr
  exact hr.of_mul_left

/-- One chart above the chosen point suffices to transport all fractions
from a given chart below it. -/
theorem lift_chart (h : j ≤ i) (y : Fibre j) (d : i.I)
    (hd : ((transition hπ ho h y).coord d).isSome) :
    ∃ (e : j.I) (_ : (y.coord e).isSome) (φ : C d →ₐ[R] C e),
      IsRegular (y.scalar d.val) ∧
      ∀ y' : Fibre j, (y'.coord e).isSome → ∀ z : C d,
        transition hπ ho h y' ∈ principal d z → y' ∈ principal e (φ z) := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, rfl⟩ := surjective_center hπ ho _ y
  rw [transition_center] at hd
  obtain ⟨e, he⟩ := (center hπ k x).cover
  have hy : ((center hπ (i * k) x).coord (Model.pair d e)).isSome := by
    apply (active_center ..).mpr
    exact ((i.chart d).U_prod (k.chart e)).ge
      ⟨(active_center ..).mp hd, (active_center ..).mp he⟩
  exact ⟨_, hy, productChartMap d e, product_regular d e _ hy,
    fun y' hy' z ↦ product_principal hπ ho d e y' hy' z⟩

theorem regular_below (h : j ≤ i) (y : Fibre j) {d : i.I}
    (hd : ((transition hπ ho h y).coord d).isSome) : IsRegular (y.scalar d.val) :=
  let ⟨_, _, _, hr, _⟩ := lift_chart hπ ho h y d hd
  hr

theorem at_exists (h : j ≤ i) (y : Fibre j) :
    ∃ f : At (transition hπ ho h y) →+* At y,
      ∀ a, f ((transition hπ ho h y).scalar a) = y.scalar a := by
  let x := transition hπ ho h y
  have hd : (x.coord x.pivot).isSome := Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩
  obtain ⟨e, he, φ, _, hc⟩ := lift_chart hπ ho h y x.pivot hd
  let g := (eval he).comp φ.toRingHom
  have hg (z : x.prime.asIdeal.primeCompl) : IsUnit (g z) :=
    unit_eval (hc y he z ⟨_, x.coord_pivot, z.property⟩)
  refine ⟨IsLocalization.lift hg, fun a ↦ ?_⟩
  change IsLocalization.lift (S := At x) hg
      (algebraMap (C x.pivot) (At x) (algebraMap R (C x.pivot) a)) = _
  rw [IsLocalization.lift_eq]
  change eval he (φ _) = _
  rw [φ.commutes, eval_base]

def transitionAt (h : j ≤ i) (y : Fibre j) :
    At (transition hπ ho h y) →+* At y := (at_exists hπ ho h y).choose

theorem transitionAt_scalar (h : j ≤ i) (y : Fibre j) (a : R) :
    transitionAt hπ ho h y ((transition hπ ho h y).scalar a) = y.scalar a :=
  (at_exists hπ ho h y).choose_spec a

variable (n : ℕ)

def transitionMod (h : j ≤ i) (y : Fibre j) :
    Residue n (transition hπ ho h y) →+* Residue n y :=
  reduceAt n _ (transitionAt_scalar hπ ho h y)

theorem transitionMod_quotient (h : j ≤ i) (y : Fibre j) (z : At (transition hπ ho h y)) :
    transitionMod hπ ho n h y (quotient n _ z) = quotient n y (transitionAt hπ ho h y z) := rfl

theorem transitionAt_eval (h : j ≤ i) (y : Fibre j) {d : i.I} {e : j.I}
    (hd : ((transition hπ ho h y).coord d).isSome)
    (he : (y.coord e).isSome) (φ : C d →ₐ[R] C e) (a : C d) :
    transitionAt hπ ho h y (eval hd a) = eval he (φ a) := by
  have H : (transitionAt hπ ho h y).comp (eval hd) = (eval he).comp φ.toRingHom := by
    refine chart_unique y.scalar d (regular_below hπ ho h y hd) _ _ (fun b ↦ ?_) (fun b ↦ ?_)
    · rw [RingHom.comp_apply, eval_base, transitionAt_scalar]
    change eval he (φ _) = _
    rw [φ.commutes, eval_base]
  exact DFunLike.congr_fun H a

theorem transitionMod_eval (h : j ≤ i) (y : Fibre j) {d : i.I} {e : j.I}
    (hd : ((transition hπ ho h y).coord d).isSome)
    (he : (y.coord e).isSome) (φ : C d →ₐ[R] C e) (a : C d) :
    transitionMod hπ ho n h y (atMod n hd a) = atMod n he (φ a) :=
  congrArg (quotient n y) (transitionAt_eval hπ ho h y hd he φ a)

abbrev pullOpenSet (h : j ≤ i) (U : Opens (Fibre i)) : Opens (Fibre j) :=
  ⟨transition hπ ho h ⁻¹' (U : Set (Fibre i)), U.isOpen.preimage (transition_continuous hπ ho h)⟩

/-- Pullback of a regular section is regular. The proof uses the same
chart and fraction on an entire neighbourhood of each target point. -/
theorem regular_transition (h : j ≤ i) (U : Opens (Fibre i)) (s : sections n U) :
    (regular n j).pred fun y : pullOpenSet hπ ho h U ↦
      transitionMod hπ ho n h y.val (s.val ⟨_, y.property⟩) := by
  intro y
  let x := transition hπ ho h y.val
  obtain ⟨d, hd⟩ := x.cover
  obtain ⟨e, he, φ, _, hp⟩ := lift_chart hπ ho h y.val d hd
  obtain ⟨V, hx, hVU, a, b, hf⟩ := loc_fraction n s.val s.property x y.property d hd
  let W := pullOpenSet hπ ho h V ⊓ chartOpen e 1
  have hw : W ≤ pullOpenSet hπ ho h U := fun _ hw ↦ hVU hw.1
  refine ⟨W, ⟨hx, (mem_principal_one ..).mpr he⟩, homOfLE hw, e, φ a, φ b, fun w ↦ ?_⟩
  let p : V := ⟨transition hπ ho h w.val, w.property.1⟩
  obtain ⟨hb, hb'⟩ := hf p
  have he' : (w.val.coord e).isSome := (mem_principal_one ..).mp w.property.2
  refine ⟨hp w he' b hb, ?_⟩
  have hh := congrArg (transitionMod hπ ho n h w.val) hb'
  rw [map_mul] at hh
  rw [← transitionMod_eval hπ ho n h w.val (active hb) he' φ b,
    ← transitionMod_eval hπ ho n h w.val (active hb) he' φ a]
  exact hh

def sectionTransition (h : j ≤ i) (U : Opens (Fibre i)) (s : sections n U) :
    sections n (pullOpenSet hπ ho h U) :=
  ⟨fun y ↦ transitionMod hπ ho n h y.val (s.val ⟨_, y.property⟩),
    regular_transition hπ ho n h U s⟩

section Germ
omit [TopologicalSpace B] [IsTopologicalRing B]

abbrev ModStalk (x : Fibre i) := GermMap.Stalk (additiveSheaf n i) x

def identify (x : Fibre i) : ModStalk n x ≃+ Residue n x :=
  (additiveStalkIso n x).addCommGroupIsoToAddEquiv

theorem identify_germ (x : Fibre i) (U : Opens (Fibre i)) (hx : x ∈ U) (s : sections n U) :
    identify n x (GermMap.germ (additiveSheaf n i) U x hx s) = s.val ⟨x, hx⟩ :=
  additiveStalkIso_germ n x U hx s

def liftStalk {x : Fibre i} {y : Fibre j}
    (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a) :
    ModStalk n x →+ ModStalk n y :=
  (identify n y).symm.toAddMonoidHom.comp
    ((reduceAt n f hf).toAddMonoidHom.comp (identify n x).toAddMonoidHom)

theorem identify_liftStalk {x : Fibre i} {y : Fibre j}
    (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a) (z : ModStalk n x) :
    identify n y (liftStalk n f hf z) = reduceAt n f hf (identify n x z) :=
  (identify n y).apply_symm_apply _

theorem liftStalk_id {x y : Fibre i} (he : x = y)
    (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a) :
    HEq (liftStalk n f hf) (AddMonoidHom.id (ModStalk n y)) := by
  subst x
  have hh : f = RingHom.id (At y) := at_unique y y.scalar (scalar_regular y) f _ hf (fun _ ↦ rfl)
  subst f
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro z
  apply (identify n y).injective
  rw [identify_liftStalk, AddMonoidHom.id_apply]
  obtain ⟨w, hw⟩ := quotient_surjective n y (identify n y z)
  rw [← hw, reduceAt_quotient, RingHom.id_apply]

theorem liftStalk_comp {x x' : Fibre i} {y : Fibre j} {z : Fibre k}
    (he : x = x') (hr : IsRegular (z.scalar x'.pivot.val))
    (f : At x →+* At y) (hf : ∀ a, f (x.scalar a) = y.scalar a)
    (g : At y →+* At z) (hg : ∀ a, g (y.scalar a) = z.scalar a)
    (r : At x' →+* At z) (hr' : ∀ a, r (x'.scalar a) = z.scalar a) :
    HEq ((liftStalk n g hg).comp (liftStalk n f hf)) (liftStalk n r hr') := by
  subst x
  have hh : g.comp f = r := by
    refine at_unique x' z.scalar hr _ _ (fun a ↦ ?_) hr'
    rw [RingHom.comp_apply, hf, hg]
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro t
  apply (identify n z).injective
  rw [AddMonoidHom.comp_apply, identify_liftStalk, identify_liftStalk, identify_liftStalk]
  obtain ⟨w, hw⟩ := quotient_surjective n x' (identify n x' t)
  rw [← hw, reduceAt_quotient, reduceAt_quotient, reduceAt_quotient]
  exact congrArg (quotient n z) (DFunLike.congr_fun hh w)

end Germ

def transitionStalk (h : j ≤ i) (y : Fibre j) :
    ModStalk n (transition hπ ho h y) →+ ModStalk n y :=
  liftStalk n _ (transitionAt_scalar hπ ho h y)

theorem transitionStalk_apply (h : j ≤ i) (y : Fibre j)
    (z : ModStalk n (transition hπ ho h y)) :
    identify n y (transitionStalk hπ ho n h y z) =
    transitionMod hπ ho n h y (identify n _ z) :=
  identify_liftStalk n _ (transitionAt_scalar hπ ho h y) z

abbrev step (h : j ≤ i) :
    TopCat.of (Fibre j) ⟶ TopCat.of (Fibre i) :=
  TopCat.ofHom ⟨_, transition_continuous hπ ho h⟩

theorem transition_local (h : j ≤ i) :
    GermMap.Local (F := additiveSheaf n i) (G := additiveSheaf n j) (step hπ ho h)
      (transitionStalk hπ ho n h) := by
  intro U s y hy
  refine ⟨_, le_refl _, hy, sectionTransition hπ ho n h U s, fun z hz ↦ ?_⟩
  apply (identify n z).injective
  refine (identify_germ n z _ hz (sectionTransition hπ ho n h U s)).trans ?_
  exact ((transitionStalk_apply hπ ho n h z _).trans
    (congrArg (transitionMod hπ ho n h z) (identify_germ n _ U hz s))).symm

variable [IsTateRing B]

/-- A coefficient system of actual sheaves on the model fibres. -/
def coefficients : Coefficients (projections hπ ho) where
  F i := additiveSheaf n (OrderDual.ofDual i)
  a {_ _} h := GermMap.glue _ _ (transition_local hπ ho n h)
  id i := by
    refine GermMap.glue_id_of_eq (transition_local hπ ho n (le_refl (OrderDual.ofDual i)))
      ((projections hπ ho).id i) ?_
    intro x
    exact liftStalk_id n (ConcreteCategory.congr_hom ((projections hπ ho).id i) x)
      _ (transitionAt_scalar hπ ho (le_refl (OrderDual.ofDual i)) x)
  comp {i j k} h g := by
    refine GermMap.glue_comp_of_eq _ _ (transition_local hπ ho n h)
      _ _ (transition_local hπ ho n g) (transition_local hπ ho n (h.trans g))
      ((projections hπ ho).comp h g) ?_
    intro z
    let t : OrderDual.ofDual k ≤ OrderDual.ofDual i := h.trans g
    let x := transition hπ ho t z
    have hd : (x.coord x.pivot).isSome := Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩
    exact liftStalk_comp n (ConcreteCategory.congr_hom ((projections hπ ho).comp h g) z)
      (regular_below hπ ho t z hd) _ (transitionAt_scalar hπ ho h (transition hπ ho g z))
      _ (transitionAt_scalar hπ ho g z) _ (transitionAt_scalar hπ ho t z)

theorem coefficients_glue (h : j ≤ i) :
    (coefficients hπ ho n).a (i := OrderDual.toDual i) (j := OrderDual.toDual j) h =
      GermMap.glue _ _ (transition_local hπ ho n h) := rfl

/-- On actual stalks this is exactly the reduction of the unique map of
local rings over R. -/
theorem coefficients_induced (h : j ≤ i) (y : Fibre j) :
    GermMap.induced (F := additiveSheaf n i) (G := additiveSheaf n j)
      (step hπ ho h) ((coefficients hπ ho n).a
        (i := OrderDual.toDual i) (j := OrderDual.toDual j) h) y =
      transitionStalk hπ ho n h y :=
  GermMap.induced_glue _ _ (transition_local hπ ho n h) y

theorem coefficients_section (h : j ≤ i) (U : Opens (Fibre i)) (s : sections n U) :
    ((coefficients hπ ho n).a (i := OrderDual.toDual i) (j := OrderDual.toDual j) h).hom.app
      (Opposite.op U) s = sectionTransition hπ ho n h U s := by
  apply GermMap.section_ext (additiveSheaf n j) (pullOpenSet hπ ho h U)
  intro y hy
  refine (GermMap.germ_glue _ _ (transition_local hπ ho n h) U s y hy).trans ?_
  apply (identify n y).injective
  exact ((transitionStalk_apply hπ ho n h y _).trans
    (congrArg (transitionMod hπ ho n h y) (identify_germ n _ U hy s))).trans
    (identify_germ n y _ hy (sectionTransition hπ ho n h U s)).symm

end ScottishThirtyNine.Charts.Center.Fibre
end
