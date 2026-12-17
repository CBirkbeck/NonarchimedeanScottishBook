module
public import LocalPerfectoid.Questions.Q39.Limit
public import TauCeti.Topology.Spectral.PatchCriterion
public import TauCeti.Topology.Spectral.Limits.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Spectral special fibres of admissible blowups

At one stage we glue the special fibres of all the affine blowup charts
by equality of prime ideals on their principal overlaps. The adic spectrum
surjects spectrally onto each stage. Multiplication of ideals gives the
transition maps.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Center
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology TopologicalSpace
open scoped Classical
universe v
variable {B : Type v} [CommRing B] [TopologicalSpace B] {R : Subring B}
  {π : R}

/-- One finitely generated ideal containing a power of π. -/
@[ext] structure Model (π : R) where
  I : Ideal R
  fg : I.FG
  adm : ∃ n : ℕ, π ^ n ∈ I

namespace Model

def chart (i : Model π) (d : i.I) : Index π := ⟨i.I, i.fg, i.adm, d, d.property⟩

instance : One (Model π) where
  one := ⟨⊤, Ideal.fg_top _, ⟨0, Submodule.mem_top⟩⟩

instance : Mul (Model π) where
  mul i j := ⟨i.I * j.I, i.fg.mul j.fg, by
    obtain ⟨m, hm⟩ := i.adm
    obtain ⟨n, hn⟩ := j.adm
    exact ⟨m + n, by rw [pow_add]; exact Ideal.mul_mem_mul hm hn⟩⟩

def pair {i j : Model π} (d : i.I) (e : j.I) : (i * j).I :=
  ⟨d.val * e.val, Ideal.mul_mem_mul d.property e.property⟩

instance : Preorder (Model π) where
  le i j := ∃ k, i = j * k
  le_refl i := ⟨1, Model.ext (by change i.I = i.I * ⊤; simp)⟩
  le_trans i j k hij hjk := by
    obtain ⟨r, rfl⟩ := hij
    obtain ⟨s, rfl⟩ := hjk
    exact ⟨s * r, Model.ext (mul_assoc k.I s.I r.I)⟩

omit [TopologicalSpace B] in
theorem le_left (i j : Model π) : i * j ≤ i := ⟨j, rfl⟩

omit [TopologicalSpace B] in
theorem le_right (i j : Model π) : i * j ≤ j := ⟨i, Model.ext (mul_comm i.I j.I)⟩

instance : Nonempty (Model π) := ⟨1⟩

instance : IsCodirectedOrder (Model π) where
  directed i j := ⟨i * j, le_left i j, le_right i j⟩

end Model

/-- One special fibre, in affine coordinates. A point belongs to at least
one chart and is determined in each chart by a prime above π. On each
principal overlap the two primes must come from a common prime of the
overlap ring. -/
@[ext] structure Fibre (i : Model π) where
  coord : ∀ d : i.I, Option (i.chart d).Spec
  special : ∀ d p, coord d = some p → algebraMap R (i.chart d).C π ∈ p.asIdeal
  cover : ∃ d, (coord d).isSome
  changeChart : ∀ d e : i.I, ∀ p, coord d = some p → ∀ z : (i.chart d).C,
    algebraMap R _ d.val * z = algebraMap R _ e.val → z ∉ p.asIdeal → (coord e).isSome
  overlap : ∀ d e : i.I, ∀ p q, coord d = some p → coord e = some q →
    ∃ r : ((i.chart d).prod (i.chart e)).Spec,
      (∀ φ : (i.chart d).C →ₐ[R] ((i.chart d).prod (i.chart e)).C,
        PrimeSpectrum.comap φ.toRingHom r = p) ∧
      (∀ ψ : (i.chart e).C →ₐ[R] ((i.chart d).prod (i.chart e)).C,
        PrimeSpectrum.comap ψ.toRingHom r = q)

namespace Fibre
variable {i j : Model π} {d e : i.I}

/-- Projection of a compatible family onto the specified model. -/
def ofLimit (i : Model π) (y : Limit π) : Fibre i where
  coord d := y.coord (i.chart d)
  special _ _ := y.compat.special _ _
  cover := by
    obtain ⟨d, hd, h⟩ := y.compat.cover i.I i.fg i.adm
    exact ⟨⟨d, hd⟩, h⟩
  changeChart d e := y.compat.changeChart (i.chart d) (i.chart e) rfl
  overlap d e p q hp hq := by
    obtain ⟨r, _, h⟩ := y.compat.product (i.chart d) (i.chart e) p q hp hq
    exact ⟨r, h⟩

def center (hπ : IsPseudoUniformizer (π : B)) (i : Model π) (x : spa R) : Fibre i :=
  ofLimit i (toLimit hπ x)

omit [TopologicalSpace B] in
private theorem coord_le {x y : Fibre i} {p : (i.chart d).Spec}
    (hx : x.coord d = some p) (hy : y.coord d = some p)
    {q : (i.chart e).Spec} (he : x.coord e = some q) : y.coord e = some q := by
  let u := i.chart d
  let v := i.chart e
  obtain ⟨φ⟩ := u.left_map v
  obtain ⟨ψ⟩ := u.right_map v
  obtain ⟨z, hz⟩ := divides d.property e.property
  obtain ⟨hφ, hopen⟩ := u.overlap_open v rfl φ hz.symm
  obtain ⟨r, hl, hr⟩ := x.overlap d e p q hx he
  have hm := hopen.le (show p ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) from ⟨r, hl φ⟩)
  obtain ⟨q', he'⟩ := Option.isSome_iff_exists.mp
    (y.changeChart d e p hy z hz.symm ((PrimeSpectrum.mem_basicOpen ..).mp hm))
  obtain ⟨r', hl', hr'⟩ := y.overlap d e p q' hy he'
  have h : r = r' := hφ.injective ((hl φ).trans (hl' φ).symm)
  subst r'
  exact he'.trans (congrArg some ((hr' ψ).symm.trans (hr ψ)))

omit [TopologicalSpace B] in
/-- A single shared affine coordinate determines the stage point. -/
theorem ext_of_coord {x y : Fibre i} {p : (i.chart d).Spec}
    (hx : x.coord d = some p) (hy : y.coord d = some p) : x = y := by
  apply Fibre.ext
  funext e
  cases he : x.coord e with
  | some q => exact (coord_le hx hy he).symm
  | none =>
    cases he' : y.coord e with
    | none => rfl
    | some q => exact he.symm.trans (coord_le hy hx he')

variable (hπ : IsPseudoUniformizer (π : B))

theorem coord_center (i : Model π) (x : spa R) (d : i.I) (p : (i.chart d).Spec) :
    (center hπ i x).coord d = some p ↔ ∃ h : x ∈ (i.chart d).U, point d.property ⟨x, h⟩ = p :=
  centers_eq ..

theorem active_center (i : Model π) (x : spa R) (d : i.I) :
    ((center hπ i x).coord d).isSome ↔ x ∈ (i.chart d).U := centers_active ..

theorem surjective_center [IsTopologicalRing B] (hR : IsOpen (R : Set B)) (i : Model π) :
    Function.Surjective (center hπ i) := by
  intro y
  obtain ⟨d, hd⟩ := y.cover
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨x, hx⟩ := point_surjective d.property hR hπ i.adm p (y.special _ _ hp)
  exact ⟨x.val, ext_of_coord ((coord_center ..).mpr ⟨x.property, hx⟩) hp⟩

/-- The opens of the affine charts generate the topology. -/
def principal (d : i.I) (z : (i.chart d).C) : Set (Fibre i) :=
  {y | ∃ p, y.coord d = some p ∧ z ∉ p.asIdeal}

def generators (i : Model π) : Set (Set (Fibre i)) := {V | ∃ d z, V = principal d z}

instance : TopologicalSpace (Fibre i) := generateFrom (generators i)

omit [TopologicalSpace B] in
theorem open_principal (d : i.I) (z : (i.chart d).C) : IsOpen (principal d z) :=
  GenerateOpen.basic _ ⟨d, z, rfl⟩

omit [TopologicalSpace B] in
theorem mem_principal_one (x : Fibre i) (d : i.I) :
    x ∈ principal d 1 ↔ (x.coord d).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦
    ⟨p, hp, (Ideal.ne_top_iff_one _).mp p.isPrime.ne_top⟩⟩

instance : T0Space (Fibre i) := by
  refine (t0Space_iff_inseparable _).mpr ?_
  intro x y h
  obtain ⟨d, hd⟩ := x.cover
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((mem_principal_one y d).mp
    ((h.mem_open_iff (open_principal d 1)).mp ((mem_principal_one x d).mpr hd)))
  have he : p = q := by
    apply PrimeSpectrum.ext
    ext z
    have hw := h.mem_open_iff (open_principal d z)
    refine not_iff_not.mp ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · obtain ⟨q', hq', h'⟩ := hw.mp ⟨p, hp, hn⟩
      exact Option.some.inj (hq'.symm.trans hq) ▸ h'
    obtain ⟨p', hp', h'⟩ := hw.mpr ⟨q, hq, hn⟩
    exact Option.some.inj (hp'.symm.trans hp) ▸ h'
  subst q
  exact ext_of_coord hp hq

theorem preimage_principal (d : i.I) (z : (i.chart d).C) :
    ∃ u : Index π, center hπ i ⁻¹' principal d z = u.U :=
  principal_domain hπ (i.chart d) z

theorem preimage_chart (d : i.I) : center hπ i ⁻¹' principal d 1 = (i.chart d).U := by
  ext x
  rw [Set.mem_preimage, mem_principal_one, active_center]

theorem continuous_center (i : Model π) : Continuous (center hπ i) := by
  rw [continuous_generateFrom_iff]
  rintro V ⟨d, z, rfl⟩
  obtain ⟨u, hu⟩ := preimage_principal hπ d z
  rw [hu]
  exact u.open_U

variable [IsTopologicalRing B] [IsTateRing B]

private theorem clopen_generators (i : Model π) :
    ∀ U ∈ generators i,
      IsClopen[coinduced (center hπ i) (constructibleTopology (spa R))] U := by
  rintro V ⟨d, z, rfl⟩
  obtain ⟨u, hu⟩ := preimage_principal hπ d z
  have hh := (u.compact_U hπ.isUnit).isClopen_constructibleTopology_of_isOpen u.open_U
  rw [← hu] at hh
  exact ⟨isClosed_coinduced.mpr hh.1, isOpen_coinduced.mpr hh.2⟩

theorem spectral_center (i : Model π) : IsSpectralMap (center hπ i) := by
  refine ⟨continuous_center hπ i, fun U ho hc ↦ ?_⟩
  have h := isClopen_of_isCompact_of_isOpen_generateFrom rfl (clopen_generators hπ i) hc ho
  exact (isProConstructible_iff_isClosed.mpr (isClosed_coinduced.mp h.1)).isCompact

include hπ in
theorem spectral_stage (hR : IsOpen (R : Set B)) (i : Model π) : SpectralSpace (Fibre i) := by
  have hc : @CompactSpace (Fibre i) (coinduced (center hπ i) (constructibleTopology (spa R))) :=
    @Function.Surjective.compactSpace _ _ (constructibleTopology (spa R))
      (coinduced (center hπ i) (constructibleTopology (spa R))) (center hπ i)
      (@continuous_coinduced_rng _ _ (center hπ i) (constructibleTopology (spa R)))
      (compactSpace_constructibleTopology _) (surjective_center hπ hR i)
  exact spectralSpace_of_isClopen_generateFrom rfl hc (clopen_generators hπ i)

section Transition

def productChartMap {j : Model π} (d : i.I) (e : j.I) :
    (i.chart d).C →ₐ[R] ((i * j).chart (Model.pair d e)).C :=
  Classical.choice ((i.chart d).left_map (j.chart e))

/-- On a product stage the inverse image of a principal open is the union
of its pullbacks under the algebra maps on all product charts. -/
def pullOpen (j : Model π) (d : i.I) (z : (i.chart d).C) : Set (Fibre (i * j)) :=
  ⋃ e : j.I, principal (Model.pair d e) (productChartMap d e z)

omit [TopologicalSpace B] in
theorem open_pullOpen (j : Model π) (d : i.I) (z : (i.chart d).C) : IsOpen (pullOpen j d z) :=
  isOpen_iUnion fun _ ↦ open_principal _ _

omit [IsTopologicalRing B] [IsTateRing B] in
theorem center_pullOpen (j : Model π) (d : i.I) (z : (i.chart d).C) :
    center hπ (i * j) ⁻¹' pullOpen j d z = center hπ i ⁻¹' principal d z := by
  ext x
  have hc (e : j.I) (p : (i.chart d).Spec) (q : ((i * j).chart (Model.pair d e)).Spec)
      (hp : (center hπ i x).coord d = some p)
      (hq : (center hπ (i * j) x).coord (Model.pair d e) = some q) :
      PrimeSpectrum.comap (productChartMap d e).toRingHom q = p := by
    obtain ⟨h, rfl⟩ := (coord_center ..).mp hp
    obtain ⟨h', rfl⟩ := (coord_center ..).mp hq
    exact compatible _ _ (productChartMap d e) h h'
  rw [Set.mem_preimage, Set.mem_preimage, pullOpen, Set.mem_iUnion]
  constructor
  · rintro ⟨e, q, hq, hz⟩
    have hq' := (active_center hπ (i * j) x (Model.pair d e)).mp
      (Option.isSome_iff_exists.mpr ⟨_, hq⟩)
    have hd : x ∈ (i.chart d).U :=
      ((i.chart d).U_prod (j.chart e)).le hq' |>.1
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((active_center hπ i x d).mpr hd)
    refine ⟨p, hp, ?_⟩
    rw [← hc e p q hp hq]
    exact hz
  rintro ⟨p, hp, hz⟩
  obtain ⟨e, he⟩ := (center hπ j x).cover
  have hw := ((i.chart d).U_prod (j.chart e)).ge (show x ∈ (i.chart d).U ∩ (j.chart e).U from
    ⟨(active_center hπ i x d).mp (Option.isSome_iff_exists.mpr ⟨_, hp⟩),
    (active_center hπ j x e).mp he⟩)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    ((active_center hπ (i * j) x (Model.pair d e)).mpr hw)
  refine ⟨e, q, hq, ?_⟩
  rw [← hc e p q hp hq] at hz
  exact hz

omit [IsTopologicalRing B] [IsTateRing B] in
theorem center_refines (h : i ≤ j) (s : Set (Fibre j)) (hs : IsOpen s) :
    ∃ t : Set (Fibre i), IsOpen t ∧ center hπ i ⁻¹' t = center hπ j ⁻¹' s := by
  obtain ⟨k, rfl⟩ := h
  change GenerateOpen (generators j) s at hs
  induction hs with
  | basic U hU =>
    obtain ⟨d, z, rfl⟩ := hU
    exact ⟨_, open_pullOpen k d z, center_pullOpen hπ k d z⟩
  | univ => exact ⟨_, isOpen_univ, rfl⟩
  | inter V W _ _ hv hw =>
    obtain ⟨v, hv, ev⟩ := hv
    obtain ⟨w, hw, ew⟩ := hw
    exact ⟨_, hv.inter hw, by rw [Set.preimage_inter, ev, ew, Set.preimage_inter]⟩
  | sUnion S _ ih =>
    choose t ht he using fun s : S ↦ ih s s.property
    refine ⟨_, isOpen_iUnion ht, ?_⟩
    rw [Set.preimage_iUnion, Set.sUnion_eq_iUnion, Set.preimage_iUnion]
    exact congrArg Set.iUnion (funext he)

variable (hR : IsOpen (R : Set B))

omit [IsTateRing B] in
include hR in
theorem center_transition (h : i ≤ j) :
    ∃ f : Fibre i → Fibre j, Continuous f ∧ ∀ x, f (center hπ i x) = center hπ j x := by
  let r := Function.surjInv (surjective_center hπ hR i)
  let f := center hπ j ∘ r
  have hr : ∀ x, center hπ i (r x) = x := Function.surjInv_eq _
  have pre (s : Set (Fibre j)) (hs : IsOpen s) :
      IsOpen (f ⁻¹' s) ∧ center hπ i ⁻¹' (f ⁻¹' s) = center hπ j ⁻¹' s := by
    obtain ⟨t, ht, he⟩ := center_refines hπ h s hs
    have e : f ⁻¹' s = t := by
      ext x
      change r x ∈ center hπ j ⁻¹' s ↔ _
      rw [← he, Set.mem_preimage, hr]
    rw [e]
    exact ⟨ht, he⟩
  refine ⟨f, continuous_def.mpr (fun s hs ↦ (pre s hs).1), fun x ↦ Inseparable.eq ?_⟩
  exact inseparable_iff_forall_isOpen.mpr fun s hs ↦ Set.ext_iff.mp (pre s hs).2 x

/-- The unique continuous transition commuting with all centers. -/
def transition (h : i ≤ j) : Fibre i → Fibre j := (center_transition hπ hR h).choose

omit [IsTateRing B] in
theorem transition_center (h : i ≤ j) (x : spa R) :
    transition hπ hR h (center hπ i x) = center hπ j x :=
  (center_transition hπ hR h).choose_spec.2 x

omit [IsTateRing B] in
theorem transition_continuous (h : i ≤ j) : Continuous (transition hπ hR h) :=
  (center_transition hπ hR h).choose_spec.1

omit [IsTateRing B] in
theorem transition_surjective (h : i ≤ j) : Function.Surjective (transition hπ hR h) := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_center hπ hR j y
  exact ⟨_, transition_center hπ hR h x⟩

omit [IsTateRing B] in
theorem transition_principal (j : Model π) (d : i.I) (z : (i.chart d).C) :
    transition hπ hR (Model.le_left i j) ⁻¹' principal d z = pullOpen j d z := by
  apply Set.preimage_injective.mpr (surjective_center hπ hR (i * j))
  rw [center_pullOpen, ← Set.preimage_comp,
    show transition hπ hR (Model.le_left i j) ∘ center hπ (i * j) = center hπ i from
      funext (transition_center hπ hR (Model.le_left i j))]

theorem transition_spectral (h : i ≤ j) : IsSpectralMap (transition hπ hR h) := by
  refine ⟨transition_continuous hπ hR h, fun U ho hc ↦ ?_⟩
  have he : transition hπ hR h ∘ center hπ i = center hπ j := funext (transition_center hπ hR h)
  rw [← (surjective_center hπ hR i).image_preimage (transition hπ hR h ⁻¹' U), ← Set.preimage_comp,
    he]
  exact ((spectral_center hπ j).isCompact_preimage_of_isOpen ho hc).image
    (continuous_center hπ i)

open CategoryTheory CategoryTheory.Limits

/-- The cofiltered diagram of the individual special fibres. -/
def diagram : Model π ⥤ TopCat.{v} where
  obj i := TopCat.of (Fibre i)
  map f := TopCat.ofHom ⟨_, transition_continuous hπ hR (leOfHom f)⟩
  map_id i := by
    apply TopCat.ext
    intro y
    obtain ⟨x, rfl⟩ := surjective_center hπ hR i y
    exact transition_center hπ hR (le_refl i) x
  map_comp {i j k} f g := by
    apply TopCat.ext
    intro y
    obtain ⟨x, rfl⟩ := surjective_center hπ hR i y
    change transition hπ hR (leOfHom (f ≫ g)) _ =
      transition hπ hR (leOfHom g) (transition hπ hR (leOfHom f) _)
    rw [transition_center, transition_center, transition_center]

theorem spectral_map {i j : Model π} (f : i ⟶ j) :
    IsSpectralMap ((diagram hπ hR).map f) := transition_spectral hπ hR (leOfHom f)

def cone : Cone (diagram hπ hR) where
  pt := TopCat.of (spa R)
  π :=
    { app i := TopCat.ofHom ⟨_, continuous_center hπ i⟩
      naturality := by
        intro i j f
        exact TopCat.ext fun x ↦ (transition_center hπ hR (leOfHom f) x).symm }

/-- Every family of compatible stage points comes from a single adic point.
Constructible compactness gives existence without assumptions on residue fields. -/
theorem exists_center (y : ∀ i : Model π, Fibre i)
    (hy : ∀ i j (h : i ≤ j), transition hπ hR h (y i) = y j) :
    ∃ x : spa R, ∀ i, center hπ i x = y i := by
  let V (i : Model π) := center hπ i ⁻¹' {y i}
  have hd : Directed (· ⊇ ·) V := by
    have mono {i j : Model π} (h : i ≤ j) : V i ⊆ V j := by
      intro x hx
      change center hπ i x = y i at hx
      change center hπ j x = y j
      rw [← transition_center hπ hR h x, hx, hy]
    exact fun i j ↦ ⟨_, mono (Model.le_left i j), mono (Model.le_right i j)⟩
  have hn (i) : (V i).Nonempty := surjective_center hπ hR i (y i)
  have hc (i) : IsProConstructible (V i) := by
    have := spectral_stage hπ hR i
    exact (isProConstructible_singleton (y i)).preimage (spectral_center hπ i)
  obtain ⟨x, hx⟩ := pro_nonempty V hd hn hc
  exact ⟨x, fun i ↦ Set.mem_iInter.mp hx i⟩

include hR in
theorem center_ext {x y : spa R} (h : ∀ i : Model π, center hπ i x = center hπ i y) :
    x = y := by
  have hcoord : centers π x = centers π y := by
    funext u
    let i : Model π := ⟨u.I, u.fg, u.adm⟩
    exact congrArg (fun z : Fibre i ↦ z.coord ⟨u.d, u.mem⟩) (h i)
  exact centers_injective hR hπ hcoord

include hR hπ in
theorem continuous_of_centers {X : Type*} [TopologicalSpace X] {f : X → spa R}
    (hf : ∀ i, Continuous (center hπ i ∘ f)) : Continuous f := by
  rw [(isTopologicalBasis_spaRationalFamily R).continuous_iff]
  intro W hW
  obtain ⟨u, rfl⟩ := rational_index hR hπ hW
  let i : Model π := ⟨u.I, u.fg, u.adm⟩
  let d : i.I := ⟨u.d, u.mem⟩
  change IsOpen (f ⁻¹' (i.chart d).U)
  rw [← preimage_chart hπ d, ← Set.preimage_comp]
  exact (open_principal _ _).preimage (hf i)

theorem lift_exists (s : Cone (diagram hπ hR)) :
    ∃ m : s.pt ⟶ (cone hπ hR).pt, ∀ i, m ≫ (cone hπ hR).π.app i = s.π.app i := by
  choose g hg using fun x : s.pt ↦ exists_center hπ hR (fun i ↦ s.π.app i x)
    (fun _ _ h ↦ s.w_apply (homOfLE h) x)
  have hc : Continuous g := by
    refine continuous_of_centers hπ hR (fun i ↦ ?_)
    have he : center hπ i ∘ g = fun x ↦ s.π.app i x := funext fun x ↦ hg x i
    rw [he]
    exact (s.π.app i).hom.continuous
  exact ⟨TopCat.ofHom ⟨g, hc⟩, fun i ↦ TopCat.ext fun x ↦ hg x i⟩

/-- The adic spectrum with its center maps satisfies the categorical
inverse-limit property in topological spaces. -/
def isLimit : IsLimit (cone hπ hR) where
  lift s := (lift_exists hπ hR s).choose
  fac s := (lift_exists hπ hR s).choose_spec
  uniq s m h := by
    apply TopCat.ext
    intro x
    apply center_ext hπ hR
    intro i
    exact ConcreteCategory.congr_hom ((h i).trans
      ((lift_exists hπ hR s).choose_spec i).symm) x

end Transition

section Affine

omit [IsTateRing B]

/-- Closed subspace of the prime spectrum cut out by π. -/
abbrev Special (d : i.I) := {p : (i.chart d).Spec // algebraMap R (i.chart d).C π ∈ p.asIdeal}

variable (hR : IsOpen (R : Set B))

/-- A special-fibre prime uniquely determines the rest of its chart data. -/
def includeChart (d : i.I) (p : Special d) : Fibre i :=
  center hπ i ((point_surjective d.property hR hπ i.adm p.val p.property).choose).val

theorem coord_includeChart (d : i.I) (p : Special d) :
    (includeChart hπ hR d p).coord d = some p.val :=
  (coord_center ..).mpr ⟨(point_surjective d.property hR hπ i.adm p.val p.property).choose.property,
    (point_surjective d.property hR hπ i.adm p.val p.property).choose_spec⟩

theorem image_basicOpen (d : i.I) (z : (i.chart d).C) :
    includeChart hπ hR d '' (Subtype.val ⁻¹' (PrimeSpectrum.basicOpen z : Set _)) =
    principal d z := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, coord_includeChart hπ hR d p, (PrimeSpectrum.mem_basicOpen ..).mp hp⟩
  rintro ⟨p, hp, hz⟩
  exact ⟨⟨p, y.special _ _ hp⟩, (PrimeSpectrum.mem_basicOpen ..).mpr hz,
    ext_of_coord (coord_includeChart ..) hp⟩

theorem range_includeChart (d : i.I) : Set.range (includeChart hπ hR d) = principal d 1 := by
  rw [← image_basicOpen hπ hR]
  simp

theorem continuous_includeChart (d : i.I) : Continuous (includeChart hπ hR d) := by
  rw [continuous_generateFrom_iff]
  rintro U ⟨e, z, rfl⟩
  let u := i.chart d
  let v := i.chart e
  obtain ⟨φ⟩ := u.left_map v
  obtain ⟨ψ⟩ := u.right_map v
  obtain ⟨w, hw⟩ := divides d.property e.property
  obtain ⟨hφ, hopen⟩ := u.overlap_open v rfl φ hw.symm
  have he : includeChart hπ hR d ⁻¹' principal e z =
      (Subtype.val : Special d → u.Spec) ⁻¹' (PrimeSpectrum.comap φ.toRingHom ''
        (PrimeSpectrum.basicOpen (ψ z) : Set _)) := by
    ext p
    let y := includeChart hπ hR d p
    have hp : y.coord d = some p.val := coord_includeChart hπ hR d p
    constructor
    · rintro ⟨q, hq, hz⟩
      obtain ⟨r, hl, hr⟩ := y.overlap d e p.val q hp hq
      rw [← hr ψ] at hz
      exact ⟨r, (PrimeSpectrum.mem_basicOpen ..).mpr hz, hl φ⟩
    rintro ⟨r, hz, hr⟩
    have hm := hopen.le (show p.val ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) from ⟨r, hr⟩)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      (y.changeChart d e _ hp w hw.symm ((PrimeSpectrum.mem_basicOpen ..).mp hm))
    obtain ⟨r', hl, ht⟩ := y.overlap d e _ _ hp hq
    have hh : r' = r := hφ.injective ((hl φ).trans hr.symm)
    subst r'
    refine ⟨q, hq, ?_⟩
    rw [← ht ψ]
    exact (PrimeSpectrum.mem_basicOpen ..).mp hz
  rw [he]
  exact (hφ.isOpenMap _ (PrimeSpectrum.basicOpen _).isOpen).preimage continuous_subtypeVal

/-- The special fibre of the actual affine chart is an open subspace of
the stage space, with exactly its Zariski subspace topology. -/
theorem openEmbedding_includeChart (d : i.I) : IsOpenEmbedding (includeChart hπ hR d) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_includeChart hπ hR d)
    (fun p q he ↦ ?_) ?_
  · have hp := coord_includeChart hπ hR d p
    rw [he, coord_includeChart] at hp
    exact Subtype.ext (Option.some.inj hp.symm)
  rw [(PrimeSpectrum.isTopologicalBasis_basic_opens.induced
    (Subtype.val : Special d → (i.chart d).Spec)).isOpenMap_iff]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  rw [image_basicOpen]
  exact open_principal ..

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem iUnion_chart (i : Model π) :
    ⋃ d : i.I, principal d 1 = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, mem_principal_one, Set.mem_univ, iff_true]
  exact y.cover

include hπ hR in
/-- Every finite generating family supplies a chart cover of this stage. -/
theorem cover_generators {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → R)
    (hf : ideal f = i.I) (y : Fibre i) :
    ∃ a : ι, ∃ hd : f a ∈ i.I, y ∈ principal (i := i) ⟨f a, hd⟩ 1 := by
  obtain ⟨x, rfl⟩ := surjective_center hπ hR i y
  obtain ⟨a, ha⟩ := Center.cover f hπ.isUnit (show ∃ n : ℕ, π ^ n ∈ ideal f from hf.symm ▸ i.adm) x
  have hd : f a ∈ i.I := hf ▸ (show f a ∈ ideal f from Ideal.subset_span ⟨a, rfl⟩)
  refine ⟨a, hd, (mem_principal_one ..).mpr ((active_center ..).mpr ?_)⟩
  change x ∈ domain i.I (f a)
  rw [← hf]
  exact ha

/-- The image of a product-chart prime is its contraction under the
chart algebra map. -/
theorem transition_product (d : i.I) {j : Model π} (e : j.I)
    (p : Special (i := i * j) (Model.pair d e)) :
    (transition hπ hR (Model.le_left i j) (includeChart hπ hR (Model.pair d e) p)).coord d =
      some (PrimeSpectrum.comap (productChartMap d e).toRingHom p.val) := by
  let q := includeChart hπ hR (Model.pair d e) p
  obtain ⟨x, hx⟩ := surjective_center hπ hR (i * j) q
  have h := coord_includeChart hπ hR (Model.pair d e) p
  change q.coord _ = _ at h
  rw [← hx] at h
  obtain ⟨hw, he⟩ := (coord_center ..).mp h
  change (transition hπ hR (Model.le_left i j) q).coord d = _
  rw [← hx, transition_center, ← he]
  have hd : x ∈ (i.chart d).U := (((i.chart d).U_prod (j.chart e)).le hw).1
  exact (coord_center ..).mpr ⟨hd, (compatible _ _ (productChartMap d e) hd hw).symm⟩

section Thickening

variable {A : Type*} [CommRing A]

/-- The closed subscheme cut out by a positive power has the same
underlying chart topology, by contraction along the quotient map. -/
def thickHomeomorph (a : A) {n : ℕ} (hn : n ≠ 0) :
    PrimeSpectrum (A ⧸ Ideal.span {a ^ n}) ≃ₜ {p : PrimeSpectrum A // a ∈ p.asIdeal} := by
  let q := Ideal.Quotient.mk (Ideal.span {a ^ n})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have he : Set.range (PrimeSpectrum.comap q) = {p : PrimeSpectrum A | a ∈ p.asIdeal} := by
    rw [range_comap_of_surjective _ q hq, show RingHom.ker q = Ideal.span {a ^ n} from Ideal.mk_ker]
    ext p
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le,
      Set.singleton_subset_iff]
    exact ⟨p.isPrime.mem_of_pow_mem n, fun h ↦ Ideal.pow_mem_of_mem _ h n (Nat.pos_of_ne_zero hn)⟩
  exact (PrimeSpectrum.isEmbedding_comap_of_surjective _ q hq).toHomeomorph.trans
    (Homeomorph.setCongr he)

end Thickening

theorem thick_openEmbedding (d : i.I) {n : ℕ} (hn : n ≠ 0) :
    IsOpenEmbedding (includeChart hπ hR d ∘
      thickHomeomorph (algebraMap R (i.chart d).C π) hn) :=
  (openEmbedding_includeChart hπ hR d).comp
    (thickHomeomorph (algebraMap R (i.chart d).C π) hn).isOpenEmbedding

end Affine

section Opens

variable (hR : IsOpen (R : Set B))

omit [IsTateRing B] in
include hR in
theorem open_image_of_onStage (i : Model π) {W : Set (spa R)} (h : OnStage i.I W) :
    IsOpen (center hπ i '' W) ∧ center hπ i ⁻¹' (center hπ i '' W) = W := by
  let D := {d : i.I | (i.chart d).U ⊆ W}
  let V := ⋃ d : D, principal d.val 1
  have he : center hπ i ⁻¹' V = W := by
    ext x
    simp only [V, Set.mem_preimage, Set.mem_iUnion, mem_principal_one, active_center]
    refine ⟨fun ⟨d, hd⟩ ↦ d.property hd, fun hx ↦ ?_⟩
    obtain ⟨d, hd, hx', hs⟩ := h x hx
    exact ⟨⟨⟨d, hd⟩, hs⟩, hx'⟩
  have hi : center hπ i '' W = V := by
    rw [← he, (surjective_center hπ hR i).image_preimage]
  rw [hi]
  exact ⟨isOpen_iUnion fun _ ↦ open_principal _ _, he⟩

include hR in
/-- A finite family of compact opens on the spectrum descends to actual
compact opens of a single product refinement of any prescribed model. -/
theorem descend_opens (i : Model π) {α : Type*} [Fintype α] (W : α → Set (spa R))
    (ho : ∀ a, IsOpen (W a)) (hc : ∀ a, IsCompact (W a)) :
    ∃ j : Model π, ∀ a, ∃ V : Set (Fibre (i * j)),
      IsOpen V ∧ IsCompact V ∧ center hπ (i * j) ⁻¹' V = W a := by
  obtain ⟨v, hv⟩ := simultaneous_stage hR hπ W ho hc (i.chart 0)
  let j : Model π := ⟨v.I, v.fg, v.adm⟩
  refine ⟨j, fun a ↦ ?_⟩
  obtain ⟨h1, h2⟩ := open_image_of_onStage hπ hR (i * j) (W := W a) (hv a)
  exact ⟨_, h1, (hc a).image (continuous_center hπ (i * j)), h2⟩

end Opens

end Fibre

end ScottishThirtyNine.Charts.Center
end
