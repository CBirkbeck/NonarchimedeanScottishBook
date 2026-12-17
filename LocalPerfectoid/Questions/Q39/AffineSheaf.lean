module
public import LocalPerfectoid.Questions.Q39.ModelSheaf
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Affine comparison for the model sheaf on a thickened special fibre

At a point of a chart, contraction from the product with the pivot chart
identifies the two localizations before reduction. Reduction by πⁿ gives
the same localization of the thickened affine ring. The resulting
pointwise isomorphisms preserve locally represented fractions.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.ValuationSpectrum
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R}
  {i : Model π}

private theorem locEquiv {A S : Type v} [CommSemiring A] [CommSemiring S]
    (φ : A →+* S) (p : PrimeSpectrum A) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap φ q = p) (a : A)
    (ha : letI := φ.toAlgebra; IsLocalization.Away a S) :
    ∃ E : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal,
      ∀ z, E (algebraMap A _ z) = algebraMap S _ (φ z) := by
  subst p
  let := φ.toAlgebra
  have : IsLocalization.Away a S := ha
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers a) (Localization.AtPrime q.asIdeal) q.asIdeal
  let E := IsLocalization.algEquiv (q.asIdeal.comap φ).primeCompl
    (Localization.AtPrime (q.asIdeal.comap φ)) (Localization.AtPrime q.asIdeal)
  exact ⟨E.toRingEquiv, E.commutes⟩

private theorem localization_away (u v w : Index π) (hi : u.I = v.I)
    (hw : w = u.prod v) (φ : u.C →ₐ[R] w.C) :
    ∃ a : u.C, letI := φ.toRingHom.toAlgebra; IsLocalization.Away a ↥w.C := by
  subst w
  obtain ⟨a, ha⟩ := divides u.mem (show v.d ∈ u.I from hi.symm ▸ v.mem)
  exact ⟨a, u.overlap_away v hi φ ha.symm⟩

private theorem equiv_of_overlap {D A S : Type v} [CommSemiring D] [CommSemiring A] [CommSemiring S]
    [Algebra D A] [Algebra D S] (φ : A →ₐ[D] S)
    (p : PrimeSpectrum A) (q : PrimeSpectrum S)
    (h : PrimeSpectrum.comap φ.toRingHom q = p)
    (hw : ∃ a : A, letI := φ.toRingHom.toAlgebra; IsLocalization.Away a S) :
    ∃ E : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal,
      ∀ a : D, E (algebraMap A _ (algebraMap D A a)) =
        algebraMap S _ (algebraMap D S a) := by
  obtain ⟨a, ha⟩ := hw
  obtain ⟨E, he⟩ := locEquiv φ.toRingHom p q h a ha
  exact ⟨E, fun b ↦ (he _).trans (congrArg (algebraMap S (Localization.AtPrime q.asIdeal))
    (φ.commutes b))⟩

private theorem eval_compatible {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome)
    (f : C d →+* At x) (hf : ∀ a, f (algebraMap R (C d) a) = x.scalar a)
    (z : C d) : f z = eval hd z := by
  obtain ⟨m, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup d.property z
  have h₂ := congrArg f he
  rw [map_mul, map_pow, hf, hf] at h₂
  have h₃ := congrArg (eval hd) he
  rw [map_mul, map_pow, eval_base, eval_base] at h₃
  exact ((active_regular hd).pow m).left (h₂.trans h₃.symm)

private theorem locVia {D A B S : Type v} [CommSemiring D] [CommSemiring A] [CommSemiring B]
    [CommSemiring S]
    [Algebra D A] [Algebra D B] [Algebra D S]
    (φ : A →ₐ[D] S) (ψ : B →ₐ[D] S)
    (p : PrimeSpectrum A) (q : PrimeSpectrum B) (s : PrimeSpectrum S)
    (hl : PrimeSpectrum.comap φ.toRingHom s = p)
    (hr : PrimeSpectrum.comap ψ.toRingHom s = q)
    (hu : ∃ a : A, letI := φ.toRingHom.toAlgebra; IsLocalization.Away a S)
    (hv : ∃ b : B, letI := ψ.toRingHom.toAlgebra; IsLocalization.Away b S)
    {T : Type v} [CommSemiring T] [Algebra B T] [IsLocalization q.asIdeal.primeCompl T]
    (f : A →+* T)
    (hf : ∀ g : A →+* T,
      (∀ a, g (algebraMap D A a) = algebraMap B _ (algebraMap D B a)) → ∀ z, g z = f z) :
    letI := f.toAlgebra
    IsLocalization p.asIdeal.primeCompl T := by
  obtain ⟨E, hE⟩ := equiv_of_overlap φ p s hl hu
  obtain ⟨F, hF⟩ := equiv_of_overlap ψ q s hr hv
  let H := IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) T
  let G := (E.trans F.symm).trans H.toRingEquiv
  have hG (a : D) : G (algebraMap A _ (algebraMap D A a)) =
      algebraMap B _ (algebraMap D B a) :=
    (congrArg H (F.symm_apply_eq.mpr ((hE a).trans (hF a).symm))).trans (H.commutes _)
  let := f.toAlgebra
  refine IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl
    (AlgEquiv.ofCommutes G ?_)
  exact hf (G.toRingHom.comp (algebraMap A _)) hG

private theorem chart_localization (u v w : Index π) (hi : u.I = v.I)
    (hw : w = u.prod v) (p : u.Spec) (q : v.Spec) (s : w.Spec)
    (φ : u.C →ₐ[R] w.C) (ψ : v.C →ₐ[R] w.C)
    (hl : PrimeSpectrum.comap φ.toRingHom s = p)
    (hr : PrimeSpectrum.comap ψ.toRingHom s = q)
    {T : Type v} [CommRing T] [Algebra (↥v.C) T] [IsLocalization q.asIdeal.primeCompl T]
    (f : u.C →+* T)
    (hf : ∀ g : u.C →+* T,
      (∀ a, g (algebraMap R u.C a) = algebraMap v.C T (algebraMap R v.C a)) → ∀ z, g z = f z) :
    letI := f.toAlgebra; IsLocalization p.asIdeal.primeCompl T := by
  have h : w = v.prod u := hw.trans (by simp [Index.prod, mul_comm])
  exact locVia (A := ↥u.C) (B := ↥v.C) (S := ↥w.C) (D := ↥R)
    (T := T) φ ψ p q s hl hr
    (localization_away u v w hi hw φ)
    (localization_away v u _ hi.symm h ψ) f hf

/-- The chosen coordinate gives the same local ring as any other active chart,
including in the presence of zero divisors. -/
theorem eval_localization {x : Fibre i} {d : i.I} {p : PrimeSpectrum (C d)}
    (hd : (x.coord d).isSome) (hp : x.coord d = some p) :
    letI := (eval hd).toAlgebra
    IsLocalization p.asIdeal.primeCompl (At x) := by
  obtain ⟨s, hl, hr⟩ := x.overlap d x.pivot p x.prime hp x.coord_pivot
  obtain ⟨φ⟩ := (i.chart d).left_map (i.chart x.pivot)
  obtain ⟨ψ⟩ := (i.chart d).right_map (i.chart x.pivot)
  let alg : Algebra (↥(C x.pivot)) (At x) := inferInstance
  have hlc : IsLocalization x.prime.asIdeal.primeCompl (At x) := inferInstance
  refine @chart_localization B _ R π (i.chart d) (i.chart x.pivot) _ rfl rfl p x.prime
    s φ ψ (hl φ) (hr ψ) (At x) _ alg hlc (eval hd) ?_
  intro g hg z
  exact eval_compatible hd g (fun a ↦ hg a) z

private theorem locMod {A S D T : Type v} [CommRing A] [CommRing S] [CommRing D] [CommRing T]
    (f : A →+* S) (g : D →+* T) (s : A →+* D) (r : S →+* T)
    (hs : Function.Surjective s) (hr : Function.Surjective r)
    (hc : r.comp f = g.comp s)
    (hk : RingHom.ker r ≤ Ideal.map f (RingHom.ker s))
    (p : PrimeSpectrum D)
    (h : letI := f.toAlgebra; IsLocalization (PrimeSpectrum.comap s p).asIdeal.primeCompl S) :
    letI := g.toAlgebra; IsLocalization p.asIdeal.primeCompl T := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : IsLocalization (PrimeSpectrum.comap s p).asIdeal.primeCompl S := h
  have he : Submonoid.map s (PrimeSpectrum.comap s p).asIdeal.primeCompl =
      p.asIdeal.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    obtain ⟨z, rfl⟩ := hs y
    exact fun hz ↦ ⟨z, hz, rfl⟩
  rw [← he]
  exact IsLocalization.of_surjective _ S s hs r hr hc hk

private theorem locModSub {R L : Type v} [CommRing R] [CommRing L] [Algebra R L]
    (A : Subalgebra R L) {S D T : Type v} [CommRing S] [CommRing D] [CommRing T]
    (f : A →+* S) (g : D →+* T) (s : A →+* D) (r : S →+* T)
    (hs : Function.Surjective s) (hr : Function.Surjective r)
    (hc : r.comp f = g.comp s)
    (hk : RingHom.ker r ≤ Ideal.map f (RingHom.ker s))
    (p : PrimeSpectrum D)
    (h : letI := f.toAlgebra; IsLocalization (PrimeSpectrum.comap s p).asIdeal.primeCompl S) :
    letI := g.toAlgebra; IsLocalization p.asIdeal.primeCompl T :=
  locMod (A := ↥A) f g s r hs hr hc hk p h

abbrev modRing {A : Type v} [CommRing A] (a : A) (n : ℕ) := A ⧸ Ideal.span {a ^ n}

/-- The genuine affine chart ring of the thickening. -/
def Thick (n : ℕ) (d : i.I) : Type v :=
  modRing (algebraMap R (C d) π) n

instance (n : ℕ) (d : i.I) : CommRing (Thick n d) :=
  Ideal.Quotient.commRing (Ideal.span {algebraMap R (C d) π ^ n})

def reduceChart (n : ℕ) (d : i.I) : C d →+* Thick n d :=
  Ideal.Quotient.mk (Ideal.span {algebraMap R (C d) π ^ n})

theorem reduce_surj (n : ℕ) (d : i.I) : Function.Surjective (reduceChart n d) :=
  Ideal.Quotient.mk_surjective (I := Ideal.span {algebraMap R (C d) π ^ n})

def thickEval (n : ℕ) {x : Fibre i} {d : i.I} (hd : (x.coord d).isSome) :
    Thick n d →+* Residue n x :=
  Ideal.quotientMap (Ideal.span {x.scalar π ^ n}) (eval hd)
    (I := Ideal.span {algebraMap R (C d) π ^ n}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, eval_base]
      exact Ideal.subset_span (Set.mem_singleton _))

private theorem thickEval_ker (n : ℕ) {x : Fibre i} {d : i.I}
    (hd : (x.coord d).isSome) :
    RingHom.ker (quotient n x) ≤ Ideal.map (eval hd) (RingHom.ker (reduceChart n d)) := by
  rw [show (quotient n x).ker = Ideal.span {x.scalar π ^ n} from Ideal.mk_ker,
      show (reduceChart n d).ker = Ideal.span {algebraMap R (C d) π ^ n} from Ideal.mk_ker,
      Ideal.map_span, Set.image_singleton, map_pow, eval_base]

private theorem thickEval_comp (n : ℕ) {x : Fibre i} {d : i.I}
    (hd : (x.coord d).isSome) :
    (quotient n x).comp (eval hd) = (thickEval n hd).comp (reduceChart n d) :=
  RingHom.ext fun _ ↦ rfl

theorem thickEval_localization (n : ℕ) {x : Fibre i} {d : i.I} {p : PrimeSpectrum (Thick n d)}
    (hd : (x.coord d).isSome)
    (hp : x.coord d = some (PrimeSpectrum.comap (reduceChart n d) p)) :
    letI := (thickEval n hd).toAlgebra
    IsLocalization p.asIdeal.primeCompl (Residue n x) := by
  exact locModSub (C d) (S := At x) (D := Thick n d) (T := Residue n x)
    (eval hd) (thickEval n hd) (reduceChart n d) (quotient n x)
    (reduce_surj n d) (quotient_surjective n x) (thickEval_comp n hd) (thickEval_ker n hd) p
    (@eval_localization B _ R π i x d (PrimeSpectrum.comap (reduceChart n d) p) hd hp)

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) (d : i.I) {n : ℕ} (hn : n ≠ 0)

open AlgebraicGeometry

def thickChart : PrimeSpectrum.Top (Thick n d) ⟶ TopCat.of (Fibre i) :=
  TopCat.ofHom ⟨fun p ↦ includeChart hπ ho d (thickHomeomorph (algebraMap R (C d) π) hn p),
    (thick_openEmbedding hπ ho d hn).continuous⟩

theorem thickChart_open : Topology.IsOpenEmbedding (thickChart hπ ho d hn) :=
  thick_openEmbedding hπ ho d hn

theorem coord_thickChart (p : PrimeSpectrum (Thick n d)) :
    (thickChart hπ ho d hn p).coord d = some (PrimeSpectrum.comap (reduceChart n d) p) :=
  coord_includeChart hπ ho d _

theorem thickChart_active (p : PrimeSpectrum (Thick n d)) :
    ((thickChart hπ ho d hn p).coord d).isSome :=
  Option.isSome_iff_exists.mpr ⟨_, coord_thickChart hπ ho d hn p⟩

def thickStalk (p : PrimeSpectrum (Thick n d)) :
    Localization.AtPrime p.asIdeal ≃+* Residue n (thickChart hπ ho d hn p) :=
  letI := (thickEval n (thickChart_active hπ ho d hn p)).toAlgebra
  haveI := thickEval_localization n (thickChart_active hπ ho d hn p) (coord_thickChart hπ ho d hn p)
  (IsLocalization.algEquiv p.asIdeal.primeCompl _ _).toRingEquiv

theorem thickStalk_reduce (p : PrimeSpectrum (Thick n d)) (a : C d) :
    thickStalk hπ ho d hn p (algebraMap (Thick n d) _ (reduceChart n d a)) =
      atMod n (thickChart_active hπ ho d hn p) a := by
  let := (thickEval n (thickChart_active hπ ho d hn p)).toAlgebra
  have := thickEval_localization n (thickChart_active hπ ho d hn p)
    (coord_thickChart hπ ho d hn p)
  exact (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    (Residue n (thickChart hπ ho d hn p))).commutes (reduceChart n d a)

private theorem fraction_iff {A T : Type v} [CommRing A] [CommRing T]
    (p : PrimeSpectrum A) (E : Localization.AtPrime p.asIdeal ≃+* T)
    (z : T) (a b : A) (hb : b ∉ p.asIdeal) :
    E.symm z = LocalizedModule.mk a (⟨b, hb⟩ : p.asIdeal.primeCompl) ↔
      E (algebraMap A _ b) * z = E (algebraMap A _ a) := by
  change E.symm z = Localization.mk a (⟨b, hb⟩ : p.asIdeal.primeCompl) ↔ _
  rw [Localization.mk_eq_mk'_apply, IsLocalization.eq_mk'_iff_mul_eq, mul_comm]
  exact (E.injective.eq_iff.symm.trans (by rw [map_mul, E.apply_symm_apply]))

theorem thickStalk_fraction (p : PrimeSpectrum (Thick n d))
    (z : Residue n (thickChart hπ ho d hn p)) (a b : C d)
    (hb : reduceChart n d b ∉ p.asIdeal) :
    (thickStalk hπ ho d hn p).symm z = LocalizedModule.mk (reduceChart n d a)
      (⟨reduceChart n d b, hb⟩ : p.asIdeal.primeCompl) ↔
    atMod n (thickChart_active hπ ho d hn p) b * z =
      atMod n (thickChart_active hπ ho d hn p) a := by
  rw [fraction_iff, thickStalk_reduce, thickStalk_reduce]

abbrev thickOpen (U : Opens (PrimeSpectrum.Top (Thick n d))) : Opens (Fibre i) :=
  (thickChart_open hπ ho d hn).functor.obj U

def thickOpenEquiv (U : Opens (PrimeSpectrum.Top (Thick n d))) :
    U ≃ thickOpen hπ ho d hn U :=
  Set.BijOn.equiv (thickChart hπ ho d hn)
    ((thickChart_open hπ ho d hn).injective.injOn.bijOn_image)

def pointwise (U : Opens (PrimeSpectrum.Top (Thick n d))) :
    (∀ y : thickOpen hπ ho d hn U, Residue n y.val) ≃
      ∀ p : U, Localization.AtPrime p.val.asIdeal :=
  (Equiv.piCongrLeft (fun y : thickOpen hπ ho d hn U ↦ Residue n y.val)
    (thickOpenEquiv hπ ho d hn U)).symm.trans
      (Equiv.piCongrRight fun p ↦ (thickStalk hπ ho d hn p.val).symm.toEquiv)

abbrev affineRegular (A : Type v) [CommRing A] := StructureSheaf.isLocallyFraction A A

theorem pointwise_regular (U : Opens (PrimeSpectrum.Top (Thick n d)))
    (z : ∀ y : thickOpen hπ ho d hn U, Residue n y.val) :
    (regular n i).pred z ↔
      (affineRegular (Thick n d)).pred (pointwise hπ ho d hn U z) := by
  let f := thickChart hπ ho d hn
  constructor
  · intro hz p
    have hip : f p.val ∈ thickOpen hπ ho d hn U := ⟨p.val, p.property, rfl⟩
    obtain ⟨W, hw, j, a, b, he⟩ := loc_fraction n z hz (f p.val) hip d
      (thickChart_active hπ ho d hn p.val)
    let V := (Opens.map f).obj W ⊓ U
    refine ⟨V, ⟨hw, p.property⟩, homOfLE inf_le_right, reduceChart n d a, reduceChart n d b,
      fun q ↦ ?_⟩
    obtain ⟨hb, hu⟩ := he ⟨f q.val, q.property.1⟩
    have hb' : reduceChart n d b ∉ q.val.asIdeal := not_mem hb (coord_thickChart hπ ho d hn q.val)
    exact ⟨hb', (thickStalk_fraction hπ ho d hn q.val (z ⟨_, j q.property.1⟩) a b hb').mpr hu⟩
  rintro hz ⟨_, p, hp, rfl⟩
  obtain ⟨V, hv, j, a, b, he⟩ := hz ⟨p, hp⟩
  obtain ⟨a, rfl⟩ := reduce_surj n d a
  obtain ⟨b, rfl⟩ := reduce_surj n d b
  let k : thickOpen hπ ho d hn V ⟶ thickOpen hπ ho d hn U :=
    (thickChart_open hπ ho d hn).functor.map j
  refine ⟨thickOpen hπ ho d hn V, ⟨p, hv, rfl⟩, k, d, a, b, ?_⟩
  rintro ⟨_, q, hq, rfl⟩
  obtain ⟨hb, hu⟩ := he ⟨q, hq⟩
  have hb' : f q ∈ principal d b := ⟨_, coord_thickChart hπ ho d hn q, hb⟩
  exact ⟨hb', (thickStalk_fraction hπ ho d hn q (z ⟨_, ⟨q, j.le hq, rfl⟩⟩) a b hb).mp hu⟩

/-- The isomorphism on each open is given by evaluation at the same points. -/
def chartComparison (U : Opens (PrimeSpectrum.Top (Thick n d))) :
    sections n (thickOpen hπ ho d hn U) ≃+*
      (Spec.structureSheaf (Thick n d)).obj.obj (Opposite.op U) where
  toEquiv := (pointwise hπ ho d hn U).subtypeEquiv (pointwise_regular hπ ho d hn U)
  map_add' z w := by
    apply Subtype.ext
    funext p
    exact (thickStalk hπ ho d hn p.val).symm.map_add
      (z.val (thickOpenEquiv hπ ho d hn U p)) (w.val (thickOpenEquiv hπ ho d hn U p))
  map_mul' z w := by
    apply Subtype.ext
    funext p
    exact (thickStalk hπ ho d hn p.val).symm.map_mul
      (z.val (thickOpenEquiv hπ ho d hn U p)) (w.val (thickOpenEquiv hπ ho d hn U p))

def presheafComparison :
    (thickChart_open hπ ho d hn).functor.op ⋙ presheaf n i ≅
      (Spec.structureSheaf (Thick n d)).obj :=
  NatIso.ofComponents (fun U ↦ (chartComparison hπ ho d hn U.unop).toCommRingCatIso) (by
    intro U V f
    rfl)

/-- On the chart of denominator d the model sheaf really is the affine
structure sheaf of the chart modulo πⁿ. -/
def affineComparison :
    ((thickChart_open hπ ho d hn).sheafPullback CommRingCat).obj (sheaf n i) ≅
      Spec.structureSheaf (Thick n d) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (presheafComparison hπ ho d hn)

end ScottishThirtyNine.Charts.Center.Fibre
end
