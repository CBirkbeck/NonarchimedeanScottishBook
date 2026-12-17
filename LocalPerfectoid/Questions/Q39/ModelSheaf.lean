module
public import LocalPerfectoid.Questions.Q39.Fibre
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-! # The sheaf of local chart fractions modulo powers of π

Choose a single affine coordinate at each point and localize the chart at
its corresponding prime. Every other chart containing the point maps into
that same ring. Changes of denominator are made before reducing modulo
π, where the denominator can still be cancelled. The resulting functions
locally represented by fractions form a sheaf.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i : Model π}

abbrev C (d : i.I) := Ring i.I d.val

/-- A chosen active denominator and its special-fibre prime. -/
def pivot (x : Fibre i) : i.I := x.cover.choose

def prime (x : Fibre i) : PrimeSpectrum (C x.pivot) :=
  (Option.isSome_iff_exists.mp x.cover.choose_spec).choose

theorem coord_pivot (x : Fibre i) : x.coord x.pivot = some x.prime :=
  (Option.isSome_iff_exists.mp x.cover.choose_spec).choose_spec

abbrev At (x : Fibre i) := Localization.AtPrime x.prime.asIdeal

instance (x : Fibre i) : CommRing (At x) :=
  OreLocalization.instCommRing (R := ↥(C x.pivot)) (S := x.prime.asIdeal.primeCompl)

def scalar (x : Fibre i) : R →+* At x :=
  (algebraMap (C x.pivot) (At x)).comp (algebraMap R (C x.pivot))

def Residue (n : ℕ) (x : Fibre i) := At x ⧸ Ideal.span {scalar x π ^ n}

instance (n : ℕ) (x : Fibre i) : CommRing (Residue n x) :=
  Ideal.Quotient.commRing (Ideal.span {scalar x π ^ n})

def quotient (n : ℕ) (x : Fibre i) : At x →+* Residue n x := Ideal.Quotient.mk
    (Ideal.span {scalar x π ^ n})

theorem quotient_surjective (n : ℕ) (x : Fibre i) : Function.Surjective (quotient n x) :=
  Ideal.Quotient.mk_surjective (I := Ideal.span {scalar x π ^ n})

private theorem regular_map {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] {a : A} (ha : IsRegular a) :
    IsRegular (algebraMap A S a) := by
  rw [isRegular_iff_mem_nonZeroDivisors] at *
  exact IsLocalization.nonZeroDivisors_le_comap M S ha

theorem scalar_regular (x : Fibre i) : IsRegular (scalar x x.pivot.val) := by
  have hr : IsRegular (algebraMap R (C x.pivot) x.pivot.val) :=
    Ideal.isRegular_algebraMap_affineBlowup
  exact regular_map (A := ↥(C x.pivot)) (S := At x) x.prime.asIdeal.primeCompl hr

theorem ratio_out {d e : i.I} {x : Fibre i}
    {p : (i.chart d).Spec} (hp : x.coord d = some p)
    (he : (x.coord e).isSome) {z : C d}
    (hz : algebraMap R (C d) d.val * z = algebraMap R (C d) e.val) :
    z ∉ p.asIdeal := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨r, hl, _⟩ := x.overlap d e p q hp hq
  obtain ⟨φ⟩ := (i.chart d).left_map (i.chart e)
  have ho := ((i.chart d).overlap_open (i.chart e) rfl φ hz).2
  exact (PrimeSpectrum.mem_basicOpen ..).mp (ho.le ⟨r, hl φ⟩)

theorem ratio_unit {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) :
    ∃ u : (At x)ˣ, scalar x x.pivot.val * u.val = scalar x d.val := by
  obtain ⟨z, hz⟩ := divides x.pivot.property d.property
  have hu := IsLocalization.map_units (At x) (⟨z, ratio_out x.coord_pivot hd hz.symm⟩ :
    x.prime.asIdeal.primeCompl)
  refine ⟨hu.unit, ?_⟩
  exact (map_mul (algebraMap (C x.pivot) (At x)) _ _).symm.trans
    (congrArg (algebraMap (C x.pivot) (At x)) hz.symm)

theorem active_regular {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) :
    IsRegular (scalar x d.val) := by
  obtain ⟨u, hu⟩ := ratio_unit hd
  rw [← hu]
  exact x.scalar_regular.mul u.isUnit.isRegular

theorem active_divides {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome)
    {a : R} (ha : a ∈ i.I) : scalar x d.val ∣ scalar x a := by
  obtain ⟨u, hu⟩ := ratio_unit hd
  obtain ⟨w, hw⟩ := divides x.pivot.property ha
  have hc : scalar x x.pivot.val * algebraMap (C x.pivot) (At x) w = scalar x a :=
    (map_mul (algebraMap (C x.pivot) (At x)) _ _).symm.trans
    (congrArg (algebraMap (C x.pivot) (At x)) hw.symm)
  exact ⟨(u⁻¹).val * algebraMap (C x.pivot) (At x) w, by rw [← hu, mul_assoc, ← mul_assoc u.val,
    u.mul_inv, one_mul, hc]⟩

/-- The pre-reduction map from any chart through the point. -/
def eval {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) : C d →+* At x :=
  letI := x.scalar.toAlgebra
  (Ideal.affineBlowupLift i.I d.val (Localization.Away d.val) (B := At x)
    (Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ Ideal.mem_span_singleton.mpr (active_divides hd ha))
    (active_regular hd).left).toRingHom

theorem eval_base {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) (a : R) :
    eval hd (algebraMap R (C d) a) = x.scalar a := by
  let := x.scalar.toAlgebra
  exact (Ideal.affineBlowupLift i.I d.val (Localization.Away d.val) (B := At x)
    (Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ Ideal.mem_span_singleton.mpr (active_divides hd ha))
    (active_regular hd).left).commutes a

theorem eval_pivot (x : Fibre i) (hd : (x.coord x.pivot).isSome) :
    eval hd = algebraMap (C x.pivot) (At x) := by
  apply RingHom.ext
  intro z
  obtain ⟨m, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup x.pivot.property z
  apply (x.scalar_regular.pow m).left
  change x.scalar x.pivot.val ^ m * eval hd z = x.scalar x.pivot.val ^ m * algebraMap (C x.pivot)
    (At x) z
  nth_rw 1 [← eval_base hd]
  rw [← map_pow, ← map_mul, he, eval_base]
  have h := congrArg (algebraMap (C x.pivot) (At x)) he
  rw [map_mul, map_pow] at h
  exact h.symm

theorem not_mem {x : Fibre i} {d : i.I} {z : C d} {p : (i.chart d).Spec}
    (h : x ∈ principal d z) (hp : x.coord d = some p) : z ∉ p.asIdeal := by
  obtain ⟨q, hq, hz⟩ := h
  rwa [← Option.some.inj (hq.symm.trans hp)]

theorem active {x : Fibre i} {d : i.I} {z : C d} (h : x ∈ principal d z) :
    (x.coord d).isSome := by
  obtain ⟨p, hp, _⟩ := h
  exact Option.isSome_iff_exists.mpr ⟨p, hp⟩

/-- A function on the d-chart may be written on its overlap with the
e-chart as a single e-chart fraction, with denominator a power of d/e.
Both the identity and the open condition hold at every common point. -/
theorem convert_chart (d e : i.I) (z : C d) :
    ∃ a b : C e, ∀ (x : Fibre i) (hd : (x.coord d).isSome) (he : (x.coord e).isSome),
      eval hd z * eval he b = eval he a ∧ x ∈ principal e b ∧
        (x ∈ principal d z → x ∈ principal e a) := by
  obtain ⟨m, y, hy, hz⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup d.property z
  obtain ⟨a, ha⟩ := (show ∃ a : C e, algebraMap R (C e) e.val ^ m * a =
    algebraMap R (C e) y from (i.chart e).fraction_exists hy)
  obtain ⟨r, hr⟩ := divides e.property d.property
  have iden {T : Type v} [CommRing T] (f : C d →+* T) (g : C e →+* T) (ρ : R →+* T)
      (hf : ∀ b, f (algebraMap R (C d) b) = ρ b)
      (hg : ∀ b, g (algebraMap R (C e) b) = ρ b)
      (h : IsRegular (ρ e.val)) : f z * g (r ^ m) = g a := by
    have h₁ := congrArg f hz
    have h₂ := congrArg g ha
    have h₃ := congrArg g hr
    rw [map_mul, map_pow, hf, hf] at h₁
    rw [map_mul, map_pow, hg, hg] at h₂
    rw [map_mul, hg, hg] at h₃
    apply (h.pow m).left
    change ρ e.val ^ m * (f z * g (r ^ m)) = ρ e.val ^ m * g a
    rw [map_pow, mul_comm (f z), ← mul_assoc, ← mul_pow, ← h₃, h₁, h₂]
  refine ⟨a, r ^ m, fun x hd he ↦ ⟨iden _ _ _ (eval_base hd) (eval_base he)
    (active_regular he), ?_⟩⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp he
  have hr' : r ^ m ∉ q.asIdeal := fun h ↦ ratio_out hq hd hr.symm (q.isPrime.mem_of_pow_mem m h)
  refine ⟨⟨q, hq, hr'⟩, fun hw ↦ ⟨q, hq, ?_⟩⟩
  obtain ⟨s, hl, ht⟩ := x.overlap d e p q hp hq
  let u := i.chart d
  let v := i.chart e
  obtain ⟨φ⟩ := u.left_map v
  obtain ⟨ψ⟩ := u.right_map v
  have reg : IsRegular (algebraMap R (u.prod v).C d.val *
      algebraMap R (u.prod v).C e.val) := by
    rw [← map_mul]
    exact Ideal.isRegular_algebraMap_affineBlowup (a := (u.prod v).d)
  let φ' : C d →ₐ[R] (u.prod v).C := φ
  let ψ' : C e →ₐ[R] (u.prod v).C := ψ
  have h := iden (T := ↥(u.prod v).C) φ'.toRingHom ψ'.toRingHom
    (algebraMap R (u.prod v).C) φ'.commutes ψ'.commutes reg.of_mul_right
  have hz' := not_mem hw hp
  rw [← hl φ] at hz'
  rw [← ht ψ] at hr' ⊢
  change ψ'.toRingHom a ∉ s.asIdeal
  rw [← h]
  exact fun hm ↦ (s.isPrime.mem_or_mem hm).elim hz' hr'

theorem unit_eval {x : Fibre i} {d : i.I} {z : C d} (h : x ∈ principal d z) :
    IsUnit (eval (active h) z) := by
  obtain ⟨a, b, he⟩ := convert_chart d x.pivot z
  have hp : (x.coord x.pivot).isSome := Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩
  obtain ⟨hw, _, ha⟩ := he x (active h) hp
  rw [eval_pivot] at hw
  exact isUnit_of_mul_isUnit_left (hw.symm ▸ (IsLocalization.map_units (At x)
    (⟨a, not_mem (ha h) x.coord_pivot⟩ : x.prime.asIdeal.primeCompl)))

def atMod (n : ℕ) {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) :
    C d →+* Residue n x := (quotient n x).comp (eval hd)

theorem unit_atMod (n : ℕ) {x : Fibre i} {d : i.I} {b : C d} (hb : x ∈ principal d b) :
    IsUnit (atMod n (active hb) b) := (unit_eval hb).map (quotient n x)

theorem principal_mul {x : Fibre i} {d : i.I} {a b : C d}
    (ha : x ∈ principal d a) (hb : x ∈ principal d b) : x ∈ principal d (a * b) := by
  obtain ⟨p, hp, h⟩ := ha
  exact ⟨p, hp, fun hw ↦ (p.isPrime.mem_or_mem hw).elim h (not_mem hb hp)⟩

private theorem change_identity {T : Type*} [CommRing T] (a b u v r s z : T)
    (ha : a * r = u) (hb : b * s = v) (hz : b * z = a) : v * r * z = u * s := by
  rw [← ha, ← hb, ← hz]
  ring

theorem atMod_mul (n : ℕ) {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) (a b : C d) :
    atMod n hd (a * b) = atMod n hd a * atMod n hd b :=
  (atMod n hd).map_mul a b

theorem atMod_add (n : ℕ) {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) (a b : C d) :
    atMod n hd (a + b) = atMod n hd a + atMod n hd b :=
  (atMod n hd).map_add a b

theorem atMod_neg (n : ℕ) {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) (a : C d) :
    atMod n hd (-a) = -atMod n hd a :=
  (atMod n hd).map_neg a

theorem convert_fraction (d e : i.I) (a b : C d) :
    ∃ u v : C e, ∀ (x : Fibre i) (hb : x ∈ principal d b) (he : (x.coord e).isSome),
      x ∈ principal e v ∧ ∀ n (z : Residue n x),
        atMod n (active hb) b * z = atMod n (active hb) a →
        atMod n he v * z = atMod n he u := by
  obtain ⟨u, r, hu⟩ := convert_chart d e a
  obtain ⟨v, s, hv⟩ := convert_chart d e b
  refine ⟨u * s, v * r, fun x hb he ↦ ?_⟩
  obtain ⟨ha, hr, _⟩ := hu x (active hb) he
  obtain ⟨hb', _, hv⟩ := hv x (active hb) he
  refine ⟨principal_mul (hv hb) hr, fun n z hz ↦ ?_⟩
  rw [atMod_mul, atMod_mul]
  have ha' := congrArg (quotient n x) ha
  have hb'' := congrArg (quotient n x) hb'
  rw [map_mul] at ha' hb''
  exact change_identity _ _ _ _ _ _ z ha' hb'' hz

variable (n : ℕ)

def IsFraction {U : Opens (Fibre i)} (z : ∀ y : U, Residue n y.val) (d : i.I) : Prop :=
  ∃ a b : C d, ∀ y : U, ∃ hb : y.val ∈ principal d b,
    atMod n (active hb) b * z y = atMod n (active hb) a

theorem IsFraction.restrict {U V : Opens (Fibre i)} {z : ∀ y : U, Residue n y.val} {d : i.I}
    (hz : IsFraction n z d) (h : V ≤ U) : IsFraction n (fun y : V ↦ z ⟨_, h y.property⟩) d := by
  obtain ⟨a, b, he⟩ := hz
  exact ⟨a, b, fun y ↦ he ⟨_, h y.property⟩⟩

theorem IsFraction.convert {U : Opens (Fibre i)} {z : ∀ y : U, Residue n y.val} {d : i.I}
    (hz : IsFraction n z d) (e : i.I) (he : ∀ y : U, (y.val.coord e).isSome) :
    IsFraction n z e := by
  obtain ⟨a, b, h⟩ := hz
  obtain ⟨u, v, hh⟩ := convert_fraction d e a b
  refine ⟨u, v, fun y ↦ ?_⟩
  obtain ⟨hb, hb'⟩ := h y
  exact ⟨(hh y hb (he y)).1, (hh y hb (he y)).2 n _ hb'⟩

def fractions (i : Model π) : PrelocalPredicate (X := TopCat.of (Fibre i))
    (Residue (i := i) n) where
  pred z := ∃ d, IsFraction n z d
  res j z hz := by
    obtain ⟨d, h⟩ := hz
    exact ⟨d, h.restrict n j.le⟩

def regular (i : Model π) := (fractions n i).sheafify

def chartOpen (d : i.I) (a : C d) : Opens (Fibre i) :=
  ⟨principal d a, open_principal d a⟩

theorem loc_fraction {U : Opens (Fibre i)} (z : ∀ y : U, Residue n y.val)
    (hz : (regular n i).pred z) (x : Fibre i) (hx : x ∈ U) (d : i.I)
    (hd : (x.coord d).isSome) :
    ∃ (V : Opens (Fibre i)) (_ : x ∈ V) (h : V ≤ U),
      IsFraction n (fun y : V ↦ z ⟨_, h y.property⟩) d := by
  obtain ⟨V, hxV, f, e, he⟩ := hz ⟨x, hx⟩
  refine ⟨V ⊓ chartOpen d 1, ⟨hxV, (mem_principal_one ..).mpr hd⟩, inf_le_left.trans f.le, ?_⟩
  exact ((he.restrict n (show V ⊓ chartOpen d 1 ≤ V from inf_le_left))).convert n d
    (fun y ↦ (mem_principal_one ..).mp y.property.2)

private theorem add_fraction {T : Type*} [CommRing T] (a b c d x y : T)
    (hx : b * x = a) (hy : d * y = c) : b * d * (x + y) = a * d + c * b := by
  rw [← hx, ← hy]
  ring

private theorem mul_fraction {T : Type*} [CommRing T] (a b c d x y : T)
    (hx : b * x = a) (hy : d * y = c) : b * d * (x * y) = a * c := by
  rw [← hx, ← hy]
  ring

theorem IsFraction.add {U : Opens (Fibre i)} {z w : ∀ y : U, Residue n y.val} {d : i.I}
    (hz : IsFraction n z d) (hw : IsFraction n w d) : IsFraction n (z + w) d := by
  obtain ⟨a, b, ha⟩ := hz
  obtain ⟨c, e, hc⟩ := hw
  refine ⟨a * e + c * b, b * e, fun y ↦ ?_⟩
  obtain ⟨hb, hz⟩ := ha y
  obtain ⟨he, hw⟩ := hc y
  refine ⟨principal_mul hb he, ?_⟩
  rw [atMod_mul, atMod_add, atMod_mul, atMod_mul]
  exact add_fraction _ _ _ _ _ _ hz hw

theorem IsFraction.mul {U : Opens (Fibre i)} {z w : ∀ y : U, Residue n y.val} {d : i.I}
    (hz : IsFraction n z d) (hw : IsFraction n w d) : IsFraction n (z * w) d := by
  obtain ⟨a, b, ha⟩ := hz
  obtain ⟨c, e, hc⟩ := hw
  refine ⟨a * c, b * e, fun y ↦ ?_⟩
  obtain ⟨hb, hz⟩ := ha y
  obtain ⟨he, hw⟩ := hc y
  refine ⟨principal_mul hb he, ?_⟩
  rw [atMod_mul, atMod_mul]
  exact mul_fraction _ _ _ _ _ _ hz hw

theorem regular_pair {U : Opens (Fibre i)} {z w : ∀ y : U, Residue n y.val}
    (hz : (regular n i).pred z) (hw : (regular n i).pred w) (x : U) :
    ∃ (V : Opens (Fibre i)) (_ : x.val ∈ V) (j : V ≤ U) (d : i.I),
      IsFraction n (fun y : V ↦ z ⟨_, j y.property⟩) d ∧
        IsFraction n (fun y : V ↦ w ⟨_, j y.property⟩) d := by
  obtain ⟨d, hd⟩ := x.val.cover
  obtain ⟨V, hx, hv, hz⟩ := loc_fraction n z hz x x.property d hd
  obtain ⟨W, hy, hw, ht⟩ := loc_fraction n w hw x x.property d hd
  refine ⟨V ⊓ W, ⟨hx, hy⟩, inf_le_left.trans hv, d, ?_, ?_⟩
  · exact hz.restrict n (show V ⊓ W ≤ V from inf_le_left)
  exact ht.restrict n (show V ⊓ W ≤ W from inf_le_right)

def sections (U : Opens (Fibre i)) : Subring (∀ y : U, Residue n y.val) where
  carrier := {z | (regular n i).pred z}
  zero_mem' := by
    intro x
    obtain ⟨d, hd⟩ := x.val.cover
    refine ⟨U ⊓ chartOpen d 1, ⟨x.property, (mem_principal_one ..).mpr hd⟩,
      homOfLE inf_le_left, d, 0, 1, fun y ↦ ⟨y.property.2, ?_⟩⟩
    rw [map_zero]
    exact mul_zero _
  one_mem' := by
    intro x
    obtain ⟨d, hd⟩ := x.val.cover
    refine ⟨U ⊓ chartOpen d 1, ⟨x.property, (mem_principal_one ..).mpr hd⟩,
      homOfLE inf_le_left, d, 1, 1, fun y ↦ ⟨y.property.2, ?_⟩⟩
    exact mul_one _
  add_mem' := by
    intro z w hz hw x
    obtain ⟨V, hx, j, d, hz, hw⟩ := regular_pair n hz hw x
    exact ⟨V, hx, homOfLE j, d, hz.add n hw⟩
  mul_mem' := by
    intro z w hz hw x
    obtain ⟨V, hx, j, d, hz, hw⟩ := regular_pair n hz hw x
    exact ⟨V, hx, homOfLE j, d, hz.mul n hw⟩
  neg_mem' := by
    intro z hz x
    obtain ⟨V, hx, j, d, a, b, h⟩ := hz x
    refine ⟨V, hx, j, d, -a, b, fun y ↦ ?_⟩
    obtain ⟨hy, he⟩ := h y
    refine ⟨hy, ?_⟩
    rw [atMod_neg]
    exact (mul_neg _ _).trans (congrArg Neg.neg he)

def restrict {U V : Opens (Fibre i)} (j : V ⟶ U) : sections n U →+* sections n V where
  toFun z := ⟨fun y ↦ z.val ⟨_, j.le y.property⟩, (regular n i).res j z.val z.property⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def presheaf (i : Model π) : Presheaf CommRingCat.{v} (TopCat.of (Fibre i)) where
  obj U := CommRingCat.of (sections n U.unop)
  map j := CommRingCat.ofHom (restrict n j.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf (i : Model π) : TopCat.Sheaf CommRingCat.{v} (TopCat.of (Fibre i)) :=
  ⟨presheaf n i, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
    (subsheafToTypes (regular n i)).property⟩

def additiveSheaf (i : Model π) : TopCat.Sheaf AddCommGrpCat.{v} (TopCat.of (Fibre i)) :=
  ⟨presheaf n i ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr
      (subsheafToTypes (regular n i)).property⟩

/-- A global numerator vanishing at the center modulo πⁿ vanishes
on some principal neighbourhood. -/
private theorem away_zero {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] (a w : A)
    (h : algebraMap A S w ∣ algebraMap A S a) :
    ∃ c : M, w ∣ c.val * a := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj M z
  have he : algebraMap A S (t.val * a) = algebraMap A S (w * b) := by
    rw [map_mul, map_mul, hz, mul_comm (algebraMap A S t.val), mul_assoc, ht]
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := M) he
  exact ⟨c * t, c.val * b, by rw [Submonoid.coe_mul, mul_assoc, hc, mul_left_comm]⟩

theorem atMod_base {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) (a : R) :
    atMod n hd (algebraMap R (C d) a) = quotient n x (x.scalar a) :=
  congrArg (quotient n x) (eval_base hd a)

theorem scalar_zero (x : Fibre i) :
    quotient n x (x.scalar π ^ n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem principal_zero {d : i.I} {c a : C d}
    (h : algebraMap R (C d) π ^ n ∣ c * a)
    (y : Fibre i) (hy : y ∈ principal d c) : atMod n (active hy) a = 0 := by
  obtain ⟨b, hb⟩ := h
  let f := atMod n (active hy)
  have he := congrArg f hb
  unfold f at he
  rw [atMod_mul, atMod_mul, map_pow] at he
  rw [atMod_base, ← map_pow, scalar_zero, zero_mul] at he
  exact (unit_atMod n hy).mul_left_cancel (he.trans (mul_zero _).symm)

theorem pivot_zero (x : Fibre i) (hx : (x.coord x.pivot).isSome)
    (a : C x.pivot) (h : atMod n hx a = 0) :
    ∃ c : C x.pivot, x ∈ principal x.pivot c ∧
      ∀ (y : Fibre i) (hy : y ∈ principal x.pivot c),
        atMod n (active hy) a = 0 := by
  change quotient n x (eval hx a) = 0 at h
  rw [eval_pivot] at h
  have hw : algebraMap (C x.pivot) (At x) ((algebraMap R (C x.pivot) π) ^ n) ∣
      algebraMap (C x.pivot) (At x) a := by
    rw [map_pow]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine (away_zero (A := ↥(C x.pivot)) (S := At x) x.prime.asIdeal.primeCompl a _ hw).elim ?_
  exact fun c hc ↦ ⟨c, ⟨x.prime, x.coord_pivot, c.property⟩, principal_zero n hc⟩

def fraction (d : i.I) (a b : C d) : sections n (chartOpen d b) := by
  let z : ∀ y : chartOpen d b, Residue n y.val := fun y ↦
    (↑(unit_atMod n y.property).unit⁻¹ : Residue n y.val) * atMod n (active y.property) a
  have he : IsFraction n z d := by
    refine ⟨a, b, fun y ↦ ⟨y.property, ?_⟩⟩
    unfold z
    rw [← mul_assoc, (unit_atMod n y.property).mul_val_inv, one_mul]
  exact ⟨z, PrelocalPredicate.sheafifyOf (P := fractions n i) ⟨d, he⟩⟩

/-- Evaluation in the chosen local ring modulo πⁿ. -/
def sectionValue {U : Opens (Fibre i)} (x : Fibre i) (hx : x ∈ U) :
    sections n U →+* Residue n x where
  toFun z := z.val ⟨x, hx⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

theorem section_loc_zero {U : Opens (Fibre i)} (x : Fibre i) (hx : x ∈ U)
    (z : sections n U) (hz : sectionValue n x hx z = 0) :
    ∃ (W : Opens (Fibre i)) (_ : x ∈ W) (j : W ⟶ U), restrict n j z = 0 := by
  have hd : (x.coord x.pivot).isSome := Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩
  obtain ⟨V, hxV, j, a, b, he⟩ := loc_fraction n z.val z.property x hx x.pivot hd
  obtain ⟨hb, h⟩ := he ⟨x, hxV⟩
  have h0 : atMod n hd a = 0 := h.symm.trans ((congrArg (atMod n hd b * ·) hz).trans (mul_zero _))
  obtain ⟨c, hc, hw⟩ := pivot_zero n x hd a h0
  refine ⟨V ⊓ chartOpen x.pivot c, ⟨hxV, hc⟩, homOfLE (inf_le_left.trans j), ?_⟩
  apply Subtype.ext
  funext y
  obtain ⟨hby, hy⟩ := he ⟨y.val, y.property.1⟩
  apply (unit_atMod n hby).mul_left_cancel
  exact hy.trans ((hw y.val y.property.2).trans (mul_zero _).symm)

theorem section_surj (x : Fibre i) (z : Residue n x) :
    ∃ (U : Opens (Fibre i)) (hx : x ∈ U) (s : sections n U), sectionValue n x hx s = z := by
  obtain ⟨v, rfl⟩ := quotient_surjective n x z
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj x.prime.asIdeal.primeCompl v
  have hb : x ∈ principal x.pivot b.val := ⟨_, x.coord_pivot, b.property⟩
  refine ⟨chartOpen x.pivot b.val, hb, fraction n x.pivot a b, ?_⟩
  apply (unit_atMod n hb).mul_left_cancel
  have hv : atMod n (active hb) b.val * quotient n x v = atMod n (active hb) a := by
    change quotient n x (eval _ b.val) * quotient n x v = quotient n x (eval _ a)
    rw [eval_pivot, ← map_mul, mul_comm, he]
  exact ((mul_assoc _ _ _).symm.trans
    (by rw [(unit_atMod n hb).mul_val_inv, one_mul])).trans hv.symm

def valueCocone (x : Fibre i) :
    Cocone ((OpenNhds.inclusion (X := TopCat.of (Fibre i)) x).op ⋙ presheaf n i) where
  pt := CommRingCat.of (Residue n x)
  ι :=
    { app U := CommRingCat.ofHom (sectionValue n (U := U.unop.val) x U.unop.property)
      naturality := fun _ _ _ ↦ rfl }

def valueStalk (x : Fibre i) :
    (presheaf n i).stalk x ⟶ CommRingCat.of (Residue n x) :=
  colimit.desc _ (valueCocone n x)

theorem germ_value (U : Opens (Fibre i)) (x : Fibre i) (hx : x ∈ U)
    (s : sections n U) :
    valueStalk n x ((presheaf n i).germ U x hx s) = sectionValue n x hx s := by
  exact colimit.ι_desc_apply (valueCocone n x)
    (Opposite.op (⟨U, hx⟩ : OpenNhds (X := TopCat.of (Fibre i)) x)) s

theorem bijective_valueStalk (x : Fibre i) : Function.Bijective (valueStalk n x) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨U, hx, s, rfl⟩ := (presheaf n i).exists_germ_eq z
    obtain ⟨V, hv, j, hj⟩ := section_loc_zero n x hx s ((germ_value n U x hx s).symm.trans hz)
    rw [← (presheaf n i).germ_res_apply j x hv s]
    change (presheaf n i).germ V x hv (restrict n j s) = _
    rw [hj]
    exact ((presheaf n i).germ V x hv).hom.map_zero
  intro z
  obtain ⟨U, hx, s, rfl⟩ := section_surj n x z
  exact ⟨_, germ_value n U x hx s⟩

def stalkIso (x : Fibre i) : (presheaf n i).stalk x ≅ CommRingCat.of (Residue n x) :=
  (RingEquiv.ofBijective (valueStalk n x).hom (bijective_valueStalk n x)).toCommRingCatIso

abbrev asGroups : CommRingCat.{v} ⥤ AddCommGrpCat.{v} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

abbrev additivePresheaf (i : Model π) : TopCat.Presheaf AddCommGrpCat.{v} (TopCat.of (Fibre i)) :=
  (additiveSheaf n i).obj

/-- Evaluation on the stalk of the sheaf of additive groups. -/
def additiveStalkIso (x : Fibre i) :
    (additivePresheaf n i).stalk x ≅ AddCommGrpCat.of (Residue n x) :=
  (preservesColimitIso asGroups ((OpenNhds.inclusion (X := TopCat.of (Fibre i)) x).op ⋙
      presheaf n i)).symm ≪≫ asGroups.mapIso (stalkIso n x)

theorem additiveStalkIso_germ (x : Fibre i) (U : Opens (Fibre i)) (hx : x ∈ U)
    (s : sections n U) :
    (additiveStalkIso n x).hom ((additivePresheaf n i).germ U x hx s) = s.val ⟨x, hx⟩ := by
  have he := ConcreteCategory.congr_hom (ι_preservesColimitIso_inv asGroups
    ((OpenNhds.inclusion (X := TopCat.of (Fibre i)) x).op ⋙ presheaf n i) (Opposite.op ⟨U, hx⟩)) s
  exact (congrArg (fun z ↦ valueStalk n x z) he).trans (germ_value n U x hx s)

end ScottishThirtyNine.Charts.Center.Fibre
end
