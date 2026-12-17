module

public import LocalPerfectoid.Questions.Q39.Transition

/-! # Powers of an ideal and affine intersections

Passing from I to I^(k+1) preserves the special fibre with its local
rings, including after reduction by πⁿ. A product of k+1 denominators
then defines one chart above the intersection of the original charts.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Center
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.ValuationSpectrum
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i : Model π}

namespace Model

/-- Blow up a positive power of the same ideal. -/
def power (i : Model π) (k : ℕ) : Model π :=
  ⟨i.I ^ (k + 1), i.fg.pow, by
    obtain ⟨n, hn⟩ := i.adm
    exact ⟨n * (k + 1), by rw [pow_mul]; exact Ideal.pow_mem_pow hn _⟩⟩

theorem power_le (i : Model π) (k : ℕ) : i.power k ≤ i := by
  obtain ⟨n, hn⟩ := i.adm
  refine ⟨⟨i.I ^ k, i.fg.pow, ⟨n * k, by rw [pow_mul]; exact Ideal.pow_mem_pow hn _⟩⟩, ?_⟩
  exact Model.ext (pow_succ' i.I k)

def powerDen (k : ℕ) (d : i.I) : (i.power k).I :=
  ⟨d.val ^ (k + 1), Ideal.pow_mem_pow d.property _⟩

def tupleDen {k : ℕ} (t : Fin (k + 1) → i.I) : (i.power k).I :=
  ⟨∏ a, (t a).val, by
    change _ ∈ i.I ^ (k + 1)
    simpa using Ideal.prod_mem_prod (s := Finset.univ)
      (I := fun _ : Fin (k + 1) ↦ i.I) (x := fun a ↦ (t a).val) (fun a _ ↦ (t a).property)⟩

end Model

namespace Fibre

/-- On the pure power chart the base ideal is already principal,
and so is every power of it. -/
def powerChart (k : ℕ) (d : i.I) : C (Model.powerDen k d) →ₐ[R] C d := by
  have hr : IsRegular (algebraMap R (C d) d.val) := Ideal.isRegular_algebraMap_affineBlowup
  refine Ideal.affineBlowupLift (i.I ^ (k + 1)) (d.val ^ (k + 1))
    (Localization.Away (d.val ^ (k + 1))) ?_ ?_
  · rw [map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨z, hz⟩ := (i.chart d).fraction_exists ha
    exact Ideal.mem_span_singleton.mpr ⟨z, hz.symm⟩
  rw [map_pow]
  exact (hr.pow _).left

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B))

omit [IsTopologicalRing B] in
theorem tuple_domain {k : ℕ} (t : Fin (k + 1) → i.I) :
    ((i.power k).chart (Model.tupleDen t)).U = ⋂ a, (i.chart (t a)).U := by
  let f : i.I → R := Subtype.val
  have he : ideal f = i.I := by
    unfold ideal f
    rw [Subtype.range_val, Ideal.span_eq]
  have h := domain_tuple f t
  rw [he] at h
  exact h

/-- Exact intersection formula for the transition on special fibres. -/
theorem power_tuple {k : ℕ} (t : Fin (k + 1) → i.I) :
    transition hπ ho (i.power_le k) ⁻¹' (⋂ a, principal (t a) 1) =
      principal (Model.tupleDen t) 1 := by
  ext y
  obtain ⟨x, rfl⟩ := surjective_center hπ ho _ y
  simp only [Set.mem_preimage, transition_center, Set.mem_iInter, mem_principal_one,
    active_center, tuple_domain]

theorem power_tuple_open {k : ℕ} (t : Fin (k + 1) → i.I) :
    pullOpenSet hπ ho (i.power_le k) (⨅ a, chartOpen (t a) 1) =
      chartOpen (Model.tupleDen t) 1 := by
  apply SetLike.coe_injective
  change transition hπ ho (i.power_le k) ⁻¹' (↑(⨅ a, chartOpen (t a) 1) : Set (Fibre i)) = _
  rw [Opens.coe_iInf]
  exact power_tuple hπ ho t

open CategoryTheory.Limits in
/-- The intersection formula using the categorical product of open
sets in the Čech complex. -/
theorem power_tuple_pi {k : ℕ} (t : Fin (k + 1) → i.I) :
    pullOpenSet hπ ho (i.power_le k) (∏ᶜ fun a ↦ chartOpen (t a) 1) =
      chartOpen (Model.tupleDen t) 1 := by
  have he : (∏ᶜ fun a ↦ chartOpen (t a) 1) = ⨅ a, chartOpen (t a) 1 :=
    le_antisymm (le_iInf fun a ↦ (Pi.π _ a).le)
      (Pi.lift (fun a ↦ homOfLE (iInf_le (fun b ↦ chartOpen (t b) 1) a))).le
  rw [he, power_tuple_open]

theorem power_active (k : ℕ) (y : Fibre (i.power k)) (d : i.I) :
    (y.coord (Model.powerDen k d)).isSome ↔
      ((transition hπ ho (i.power_le k) y).coord d).isSome := by
  have he : Model.tupleDen (fun _ : Fin (k + 1) ↦ d) = Model.powerDen k d :=
    Subtype.ext (by simp [Model.tupleDen, Model.powerDen])
  have h := power_tuple hπ ho (fun _ : Fin (k + 1) ↦ d)
  rw [he, Set.iInter_const] at h
  rw [← mem_principal_one, ← h, Set.mem_preimage, mem_principal_one]

/-- Coordinates on the pure power charts are contractions of the
original coordinates. This determines the inverse on each affine open. -/
theorem power_coord (k : ℕ) (y : Fibre (i.power k)) (d : i.I)
    {p : (i.chart d).Spec} (hp : (transition hπ ho (i.power_le k) y).coord d = some p) :
    y.coord (Model.powerDen k d) = some (PrimeSpectrum.comap (powerChart k d).toRingHom p) := by
  have hd := (power_active hπ ho k y d).mpr (Option.isSome_iff_exists.mpr ⟨p, hp⟩)
  obtain ⟨x, rfl⟩ := surjective_center hπ ho _ y
  rw [transition_center] at hp
  obtain ⟨hx, rfl⟩ := (coord_center ..).mp hp
  have hx' := (active_center ..).mp hd
  exact (coord_center ..).mpr ⟨hx',
    (compatible _ _ (powerChart k d) hx' hx).symm⟩

theorem power_bijective (i : Model π) (k : ℕ) :
    Function.Bijective (transition hπ ho (i.power_le k)) := by
  refine ⟨fun y z he ↦ ?_, transition_surjective hπ ho _⟩
  obtain ⟨d, hd⟩ := (transition hπ ho (i.power_le k) y).cover
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  exact ext_of_coord (power_coord hπ ho k y d hp) (power_coord hπ ho k z d (he ▸ hp))

private def powerPrime (k : ℕ) (d : i.I) (p : Special d) : Special (Model.powerDen k d) :=
  ⟨PrimeSpectrum.comap (powerChart k d).toRingHom p.val, by
    change powerChart k d (algebraMap R _ π) ∈ p.val.asIdeal
    rw [(powerChart k d).commutes]
    exact p.property⟩

private theorem power_lift (k : ℕ) (y : Fibre (i.power k)) (d : i.I) (p : Special d)
    (he : transition hπ ho (i.power_le k) y = includeChart hπ ho d p) :
    y = includeChart hπ ho _ (powerPrime k d p) := by
  have hp : (transition hπ ho (i.power_le k) y).coord d = some p.val := by
    rw [he, coord_includeChart]
  exact ext_of_coord (power_coord hπ ho k y d hp) (coord_includeChart ..)

theorem power_isHomeomorph (i : Model π) (k : ℕ) :
    IsHomeomorph (transition hπ ho (i.power_le k)) := by
  refine ⟨transition_continuous .., ?_, power_bijective hπ ho i k⟩
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨d, hd⟩ := (transition hπ ho (i.power_le k) y).cover
  obtain ⟨p, hp⟩ := (range_includeChart hπ ho d).ge ((mem_principal_one ..).mpr hd)
  let back := includeChart hπ ho (Model.powerDen k d) ∘ powerPrime k d
  have hc : Continuous back := by
    apply (continuous_includeChart hπ ho _).comp
    exact ((PrimeSpectrum.continuous_comap (powerChart k d).toRingHom).comp
      continuous_subtypeVal).subtype_mk _
  refine ⟨includeChart hπ ho d '' (back ⁻¹' U), ?_,
    (openEmbedding_includeChart hπ ho d).isOpenMap _ (hU.preimage hc),
    p, ?_, hp⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz⟩ := transition_surjective hπ ho (i.power_le k) (includeChart hπ ho d q)
    exact ⟨z, (power_lift hπ ho k z d q hz).symm ▸ (show back q ∈ U from hq), hz⟩
  change includeChart hπ ho _ (powerPrime k d p) ∈ U
  rw [← power_lift hπ ho k y d p hp.symm]
  exact hy

def powerHomeomorph (i : Model π) (k : ℕ) : Fibre (i.power k) ≃ₜ Fibre i :=
  (power_isHomeomorph hπ ho i k).homeomorph _

omit [TopologicalSpace B] [IsTopologicalRing B] in
/-- A map defined in any active chart and inverting the complement of
its prime extends to the local ring in the chosen pivot chart. -/
theorem at_lift_chart {T : Type*} [CommRing T] (x : Fibre i) (d : i.I)
    (hd : (x.coord d).isSome) (g : C d →+* T)
    (hg : ∀ z, x ∈ principal d z → IsUnit (g z)) :
    ∃ f : At x →+* T, ∀ a, f (x.scalar a) = g (algebraMap R (C d) a) := by
  let u := i.chart d
  let v := i.chart x.pivot
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨q, hl, hr⟩ := x.overlap d x.pivot p x.prime hp x.coord_pivot
  obtain ⟨φ⟩ := u.left_map v
  obtain ⟨ψ⟩ := u.right_map v
  obtain ⟨r, he⟩ := divides d.property x.pivot.property
  have hrp : r ∉ p.asIdeal := ratio_out hp (Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩) he.symm
  let r' : u.C := r
  let g' : u.C →+* T := g
  let := φ.toRingHom.toAlgebra
  have : IsLocalization.Away r' ↥(u.prod v).C := u.overlap_away v rfl φ he.symm
  let H : (u.prod v).C →+* T := IsLocalization.Away.lift (g := g') r' (hg r ⟨p, hp, hrp⟩)
  have hH (z : C d) : H (φ z) = g z :=
    IsLocalization.Away.lift_eq (S := ↥(u.prod v).C) (g := g') r' (hg r ⟨p, hp, hrp⟩) z
  let F := H.comp ψ.toRingHom
  have hu : ∀ z : x.prime.asIdeal.primeCompl, IsUnit (F z.val) := by
    rintro ⟨z, hz⟩
    change z ∉ x.prime.asIdeal at hz
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj r' (ψ z)
    change ψ z * φ r ^ m = φ a at ha
    rw [← hr ψ] at hz
    have har : a ∉ p.asIdeal := by
      rw [← hl φ] at hrp ⊢
      change φ a ∉ q.asIdeal
      rw [← ha]
      exact fun h ↦ (q.isPrime.mem_or_mem h).elim hz
        (fun h' ↦ hrp (q.isPrime.mem_of_pow_mem m h'))
    have hu' := hg a ⟨p, hp, har⟩
    erw [← hH, ← ha, map_mul] at hu'
    exact isUnit_of_mul_isUnit_left hu'
  refine ⟨IsLocalization.lift hu, fun a ↦ ?_⟩
  change IsLocalization.lift (S := At x) hu
    (algebraMap (C x.pivot) (At x) (algebraMap R (C x.pivot) a)) = _
  erw [IsLocalization.lift_eq]
  change H (ψ (algebraMap R v.C a)) = _
  erw [ψ.commutes, ← φ.commutes, hH]
  rfl

/-- Any R-linear evaluation of a chart of the power in the local ring
below induces its prescribed evaluation above. -/
theorem power_transitionAt_chart (k : ℕ) (y : Fibre (i.power k))
    {d : (i.power k).I} (hd : (y.coord d).isSome)
    (φ : C d →+* At (transition hπ ho (i.power_le k) y))
    (hφ : ∀ a, φ (algebraMap R (C d) a) = (transition hπ ho (i.power_le k) y).scalar a) :
    (transitionAt hπ ho (i.power_le k) y).comp φ = eval hd :=
  chart_unique y.scalar d (active_regular hd) _ _
    (fun a ↦ by rw [RingHom.comp_apply, hφ, transitionAt_scalar]) (eval_base hd)

theorem power_inverse (k : ℕ) (y : Fibre (i.power k)) :
    ∃ f : At y →+* At (transition hπ ho (i.power_le k) y), ∀ a,
      f (y.scalar a) = (transition hπ ho (i.power_le k) y).scalar a := by
  let x := transition hπ ho (i.power_le k) y
  let e := Model.powerDen k x.pivot
  have hd : (x.coord x.pivot).isSome := Option.isSome_iff_exists.mpr ⟨_, x.coord_pivot⟩
  have he : (y.coord e).isSome := (power_active hπ ho k y _).mpr hd
  let g := (eval hd).comp (powerChart k x.pivot).toRingHom
  have hg (z : C e) (hz : y ∈ principal e z) : IsUnit (g z) :=
    unit_eval (d := x.pivot) (z := powerChart k x.pivot z) (x := x)
      ⟨_, x.coord_pivot,
        show z ∉ (PrimeSpectrum.comap (powerChart k x.pivot).toRingHom x.prime).asIdeal from
        not_mem (x := y) (d := e) (z := z) hz (power_coord hπ ho k y x.pivot x.coord_pivot)⟩
  obtain ⟨f, hf⟩ := at_lift_chart y e he g hg
  refine ⟨f, fun a ↦ ?_⟩
  rw [hf]
  change eval hd (powerChart k x.pivot (algebraMap R _ a)) = _
  rw [(powerChart k x.pivot).commutes, eval_base]

omit [TopologicalSpace B] [IsTopologicalRing B] in
private theorem at_left_inverse {j : Model π} {x : Fibre i} {y : Fibre j}
    {f : At x →+* At y} {g : At y →+* At x}
    (hf : ∀ a, f (x.scalar a) = y.scalar a) (hg : ∀ a, g (y.scalar a) = x.scalar a) :
    Function.LeftInverse g f := by
  have h : g.comp f = RingHom.id (At x) :=
    at_unique x x.scalar (scalar_regular x) _ _ (fun a ↦ by rw [RingHom.comp_apply, hf, hg])
      (fun _ ↦ rfl)
  exact fun z ↦ DFunLike.congr_fun h z

/-- The local rings agree before reduction. -/
theorem power_transitionAt (k : ℕ) (y : Fibre (i.power k)) :
    Function.Bijective (transitionAt hπ ho (i.power_le k) y) := by
  obtain ⟨g, hg⟩ := power_inverse hπ ho k y
  have hf := transitionAt_scalar hπ ho (i.power_le k) y
  exact ⟨(at_left_inverse hf hg).injective, (at_left_inverse hg hf).surjective⟩

omit [TopologicalSpace B] [IsTopologicalRing B] in
private theorem mod_left_inverse (n : ℕ) {j : Model π} {x : Fibre i} {y : Fibre j}
    {f : At x →+* At y} {g : At y →+* At x}
    (hf : ∀ a, f (x.scalar a) = y.scalar a) (hg : ∀ a, g (y.scalar a) = x.scalar a) :
    Function.LeftInverse (reduceAt n g hg) (reduceAt n f hf) := by
  intro z
  obtain ⟨w, rfl⟩ := quotient_surjective n x z
  rw [reduceAt_quotient, reduceAt_quotient, at_left_inverse hf hg w]

/-- The reduction of the actual transition on local rings is bijective. -/
theorem power_transitionMod (n k : ℕ) (y : Fibre (i.power k)) :
    Function.Bijective (transitionMod hπ ho n (i.power_le k) y) := by
  obtain ⟨g, hg⟩ := power_inverse hπ ho k y
  have hf := transitionAt_scalar hπ ho (i.power_le k) y
  exact ⟨(mod_left_inverse n hf hg).injective, (mod_left_inverse n hg hf).surjective⟩

/-- All stalk maps of the transition on sheaves modulo powers are bijections. -/
theorem power_transitionStalk (n k : ℕ) (y : Fibre (i.power k)) :
    Function.Bijective (transitionStalk hπ ho n (i.power_le k) y) := by
  let x := transition hπ ho (i.power_le k) y
  exact (identify n y).symm.bijective.comp ((power_transitionMod hπ ho n k y).comp
    (identify n x).bijective)

theorem power_coefficients_induced [IsTateRing B] (n k : ℕ) (y : Fibre (i.power k)) :
    Function.Bijective (GermMap.induced (F := additiveSheaf n i)
      (G := additiveSheaf n (i.power k)) (step hπ ho (i.power_le k))
      ((coefficients hπ ho n).a (i := OrderDual.toDual i)
        (j := OrderDual.toDual (i.power k)) (i.power_le k)) y) := by
  rw [coefficients_induced]
  exact power_transitionStalk hπ ho n k y

end Fibre
end ScottishThirtyNine.Charts.Center
end
