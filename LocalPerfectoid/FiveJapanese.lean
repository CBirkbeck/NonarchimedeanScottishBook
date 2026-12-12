module

public import TauCeti.RingTheory.UniversallyJapanese
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.Japanese.QuasiFinite
public import TauCeti.RingTheory.QuasiFinite.ZariskisMainTheorem
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.Jacobson.FiniteType
public import TauCeti.RingTheory.Jacobson.DimensionLEOne

@[expose] public section

/-! # Finite normalisation over the integers

Lift Noether normalisation of a closed fibre, then use the algebraic
Zariski main theorem in a neighbourhood of the given closed point.
-/

namespace ScottishFive

open TauCeti.Ring MvPolynomial

variable {A : Type} [CommRing A] [IsDomain A]

private theorem lift_injective {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (f : R →+* A) (t : R) (ht : f t ≠ 0) (hu : Ideal.span {t} ≠ ⊤)
    (h : RingHom.ker f ≤ Ideal.span {t}) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain _ hu]
  refine le_iInf fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
    rw [RingHom.mem_ker, map_mul] at hx
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t)
      (ih (RingHom.mem_ker.mpr ((mul_eq_zero.mp hx).resolve_left ht)))

private theorem japanese_at {R : Type} [CommRing R] [IsDomain R]
    [Algebra R A] [FaithfulSMul R A] [Algebra.FiniteType R A] [IsJapanese R]
    (m : Ideal A) [m.IsPrime] [Algebra.QuasiFiniteAt R m] :
    ∃ x ∉ m, ∀ [IsDomain (Localization.Away x)], IsJapanese (Localization.Away x) := by
  obtain ⟨D,hD,r,hr,hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) m
  refine ⟨D.val.toRingHom r,hr,?_⟩
  intro hdom
  have : Module.Finite R D := ⟨(Submodule.fg_top _).mpr hD⟩
  have : FaithfulSMul R D := .tower_bot R D A
  have : IsJapanese D := IsJapanese.of_finite R D
  let e := RingEquiv.ofBijective _ hbij
  have : IsDomain (Localization.Away r) := e.toMulEquiv.isDomain
  have : IsJapanese (Localization.Away r) :=
    isJapanese_of_isLocalization (Submonoid.powers r) (Localization.Away r)
  exact e.isJapanese

private theorem cover_closed_point [CharZero A] [Algebra.FiniteType ℤ A]
    (m : Ideal A) [m.IsMaximal] :
    ∃ x ∉ m, ∀ [IsDomain (Localization.Away x)], IsJapanese (Localization.Away x) := by
  let q := m.under ℤ
  have hq : q.IsMaximal := m.isMaximal_under_of_finiteType ℤ
  let I := q.map (algebraMap ℤ A)
  have hle : I ≤ m := Ideal.map_le_iff_le_comap.mpr le_rfl
  let k := ℤ ⧸ q
  let _ : Field k := Ideal.Quotient.field q
  let _ : Algebra k (A ⧸ I) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.le_comap_map : q ≤ I.comap (algebraMap ℤ A))
  have : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top ‹_›) hle)
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ k _
  obtain ⟨n,g,hg,hgfin⟩ := exists_finite_inj_algHom_of_fg k (A ⧸ I)
  choose y hy using fun i : Fin n => Ideal.Quotient.mk_surjective (g (X i))
  let R := MvPolynomial (Fin n) ℤ
  let f : R →+* A := (aeval y).toRingHom
  let r : R →+* MvPolynomial (Fin n) k := MvPolynomial.map (Ideal.Quotient.mk q)
  have hf : (Ideal.Quotient.mk I).comp f = g.toRingHom.comp r := by
    ext a
    · simp
    · change Ideal.Quotient.mk I ((aeval y) (X a)) = g (MvPolynomial.map _ (X a))
      rw [aeval_X,hy,map_X]
  let t := Submodule.IsPrincipal.generator q
  have ht : Ideal.span {t} = q := Ideal.span_singleton_generator q
  have hker : RingHom.ker r = Ideal.span {C t} := by
    unfold r
    rw [MvPolynomial.ker_map, Ideal.mk_ker, ← ht, Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective f := by
    refine lift_injective f (C t) ?_ ?_ ?_
    · change aeval y (C t) ≠ (0 : A)
      rw [aeval_C]
      have ht' : t ≠ 0 := by
        intro h
        exact Ring.ne_bot_of_isMaximal_of_not_isField hq Int.not_isField (by
          rw [← ht, h, Ideal.span_singleton_eq_bot])
      exact Int.cast_ne_zero.mpr ht'
    · rw [← hker]
      exact RingHom.ker_ne_top r
    · rw [← hker]
      intro a ha
      rw [RingHom.mem_ker] at *
      apply hg
      rw [map_zero]
      change (g.toRingHom.comp r) a = _
      rw [← hf, RingHom.comp_apply, ha, map_zero]
  let _ : Algebra R A := f.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ R A
  have : Module.Finite R (A ⧸ I) := by
    apply RingHom.finite_algebraMap.mp
    change ((Ideal.Quotient.mk I).comp f).Finite
    rw [hf]
    exact RingHom.Finite.comp (g := g.toRingHom) (f := r) hgfin
      (RingHom.Finite.of_surjective r
        (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective))
  have : Algebra.QuasiFiniteAt R m := by
    apply Algebra.QuasiFiniteAt.of_quasiFinite_quotient m I
    rw [show I = (q.map (algebraMap ℤ R)).map (algebraMap R A) from by
      rw [Ideal.map_map, RingHom.ext_int ((algebraMap R A).comp (algebraMap ℤ R)) (algebraMap ℤ A)]]
    apply Ideal.map_mono
    rw [Ideal.map_le_iff_le_comap, Ideal.under, Ideal.comap_comap, RingHom.ext_int ((algebraMap R A).comp (algebraMap ℤ R)) (algebraMap ℤ A)]
  exact japanese_at (R := R) m

/-- All finite-type domains over the integers are Japanese. -/
theorem int_universallyJapanese : IsUniversallyJapanese ℤ := by
  constructor
  intro A _ _ _ _
  rename_i hA i h
  cases Subsingleton.elim i (Ring.toIntAlgebra A)
  obtain ⟨p,hp⟩ := CharP.exists A
  rcases CharP.char_is_prime_or_zero A p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    let _ := ZMod.algebra A p
    have : Algebra.FiniteType (ZMod p) A :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) _
    exact IsUniversallyJapanese.isJapanese (ZMod p) A
  · have : CharZero A := CharP.charP_to_charZero A
    let t : Set A := {x | ∀ [IsDomain (Localization.Away x)], IsJapanese (Localization.Away x)}
    refine IsJapanese.of_span_eq_top (t := t) ?_ (fun _ hx => hx)
    by_contra hne
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x,hx,hj⟩ := cover_closed_point m
    exact hx (hle (Ideal.subset_span (show x ∈ t from hj)))

end ScottishFive
