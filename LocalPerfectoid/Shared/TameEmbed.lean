module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.UniformRing

/-!
# Equal-norm substitutions on the completed algebraic closure

For a parameter of norm strictly between zero and one, evaluation on
rational functions over a finite field depends in norm only on the norm
of the parameter. Extend the resulting isometry by completion, then by
algebraic closure using uniqueness of the spectral norm, and finally by
completion again.
-/

public section

open Polynomial IntermediateField

namespace ScottishBookTame

variable {K : Type} [NormedField K] [IsUltrametricDist K]


section Evaluation

variable {F : Type} [Field F] [Fintype F] [Algebra F K]

omit [IsUltrametricDist K] in
/-- The norm of a nonzero coefficient from the finite field is one. -/
private theorem coeff_norm {a : F} (ha : a ≠ 0) :
    ‖algebraMap F K a‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Fintype.card F - 1, Nat.sub_pos_of_lt Fintype.one_lt_card, ?_⟩
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]

/-- Horner induction detects the leading term of smallest degree. -/
private theorem norm_aeval_small {t x : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hx : ‖x‖ = ‖t‖) (f : F[X]) :
    ‖aeval x f‖ = ‖aeval t f‖ ∧ ‖aeval t f‖ ≤ 1 ∧
    (f.coeff 0 = 0 → ‖aeval t f‖ < 1) ∧ (f ≠ 0 → 0 < ‖aeval t f‖) := by
  induction f using Polynomial.recOnHorner with
  | M0 => simp
  | MC f a hf ha ih =>
    have h1 := ih.2.2.1 hf
    have h2 : ‖aeval x f‖ < 1 := ih.1.trans_lt h1
    have hc := coeff_norm (K := K) ha
    rw [map_add, map_add, aeval_C, aeval_C,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h2.trans_eq hc.symm).ne,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h1.trans_eq hc.symm).ne,
      hc, max_eq_right h1.le, max_eq_right h2.le]
    simp [hf, ha]
  | MX f hf ih =>
    have hlt : ‖aeval t f‖ * ‖t‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left ht.le ih.2.1) ht'
    rw [map_mul, map_mul, aeval_X, aeval_X, norm_mul, norm_mul, hx, ih.1]
    exact ⟨rfl, hlt.le, fun _ => hlt, fun _ => mul_pos (ih.2.2.2 hf) ht⟩

private theorem transcendental_of_small (F : Type) [Field F] [Fintype F] [Algebra F K]
    {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) : Transcendental F t := by
  rintro ⟨f, hf, he⟩
  exact (norm_pos_iff.mp ((norm_aeval_small ht ht' rfl f).2.2.2 hf)) he

private theorem substitution_rat (F : Type) [Field F] [Fintype F] [Algebra F K]
    (t x : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (hx : ‖x‖ = ‖t‖) :
    ∃ f : (F⟮t⟯ : IntermediateField F K) →+* K, Isometry f ∧ f (AdjoinSimple.gen F t) = x := by
  have ht0 := transcendental_of_small F ht ht'
  have hx0 := transcendental_of_small F (ht.trans_eq hx.symm) (hx.trans_lt ht')
  let e := RatFunc.algEquivOfTranscendental t ht0
  let d := RatFunc.algEquivOfTranscendental x hx0
  let f := F⟮x⟯.val.toRingHom.comp ((e.symm.trans d).toRingEquiv.toRingHom)
  refine ⟨f, AddMonoidHomClass.isometry_of_norm _ ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change ‖(d (e.symm (e z)) : K)‖ = ‖(e z : K)‖
    rw [e.symm_apply_apply]
    unfold d e
    rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply,
      norm_div, norm_div, (norm_aeval_small ht ht' hx z.num).1,
      (norm_aeval_small ht ht' hx z.denom).1]
  · change (d (e.symm (AdjoinSimple.gen F t)) : K) = x
    unfold e d
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

end Evaluation

section Extension

variable {B L : Type} [NormedField B] [NormedField L]

omit [IsUltrametricDist K] in
/-- Extension of an isometric ring homomorphism to a completion. -/
private theorem extend_iso [CompleteSpace K] (i : B →+* L) (hi : Isometry i)
    (hd : DenseRange i) (f : B →+* K) (hf : Isometry f) :
    ∃ g : L →+* K, Isometry g ∧ ∀ y, g (i y) = f y := by
  let g := IsDenseInducing.extendRingHom hi.isUniformInducing hd hf.uniformContinuous
  have hg : Continuous g :=
    IsDenseInducing.continuous_extendRingHom hi.isUniformInducing hd hf.uniformContinuous
  have he : ∀ y, g (i y) = f y :=
    IsDenseInducing.extendRingHom_eq hi.isUniformInducing hd hf.uniformContinuous
  refine ⟨g, AddMonoidHomClass.isometry_of_norm _ ?_, he⟩
  intro z
  refine hd.induction_on (p := fun y => ‖g y‖ = ‖y‖) z
    (isClosed_eq hg.norm continuous_norm) (fun y => ?_)
  rw [he, hf.norm_map_of_map_zero (map_zero f), hi.norm_map_of_map_zero (map_zero i)]

omit [IsUltrametricDist K] in
/-- Extend to an algebraic extension of a complete base. The pullback
of the target norm and the original norm are both the spectral norm. -/
private theorem extend_algebraic {A : Type} [NontriviallyNormedField A]
    [IsUltrametricDist A] [CompleteSpace A] [Algebra A L] [Algebra.IsAlgebraic A L]
    [IsAlgClosed K] (hL : ∀ a : A, ‖algebraMap A L a‖ = ‖a‖)
    (f : A →+* K) (hf : Isometry f) :
    ∃ g : L →+* K, Isometry g ∧ ∀ a : A, g (algebraMap A L a) = f a := by
  let : Algebra A K := f.toAlgebra
  let d : L →ₐ[A] K := IsAlgClosed.lift
  let g : L →+* K := d.toRingHom
  have he : ∀ a : A, g (algebraMap A L a) = f a := fun a => d.commutes a
  refine ⟨g, AddMonoidHomClass.isometry_of_norm _ ?_, he⟩
  let v := (NormedField.toAbsoluteValue K).comp (f := g) g.injective
  have hv : ∀ a : A, v (algebraMap A L a) = ‖a‖ := by
    intro a
    change ‖g (algebraMap A L a)‖ = _
    rw [he, hf.norm_map_of_map_zero (map_zero f)]
  intro y
  exact (spectralNorm_unique_field_norm_ext (f := v) hv y).trans
    (spectralNorm_unique_field_norm_ext (f := NormedField.toAbsoluteValue L) hL y).symm

end Extension

variable [CompleteSpace K] [IsAlgClosed K]

omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] in
private theorem dense_algebraics_over {t : K}
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})
    (A : Subfield K) (hta : t ∈ A) :
    DenseRange (algebraicClosure A K).val.toRingHom := by
  let T := Subfield.closure ({t} : Set K)
  have hle : T ≤ A := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hta)
  let : Algebra T A := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower T A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply hd.mono
  intro z hz
  have halg : IsAlgebraic T z := hz
  exact ⟨⟨z, mem_algebraicClosure_iff.mpr (halg.tower_top A)⟩, rfl⟩

private theorem extend_subfield (S : Subfield K) (t : K) (htS : t ∈ S)
    (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})
    (f : S →+* K) (hf : Isometry f) :
    ∃ g : K →+* K, Isometry g ∧ g t = f ⟨t, htS⟩ := by
  let A := S.topologicalClosure
  let i : S →+* A := Subfield.inclusion S.le_topologicalClosure
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  have hda : DenseRange i := by
    intro a
    apply closure_subtype.mpr
    have h : (S : Set K) ⊆ Subtype.val '' Set.range i :=
      fun y hy => ⟨i ⟨y, hy⟩, ⟨_, rfl⟩, rfl⟩
    exact closure_mono h a.property
  obtain ⟨u, hu, hue⟩ := extend_iso i hi hda f hf
  let a : A := i ⟨t, htS⟩
  let : NontriviallyNormedField A :=
    NontriviallyNormedField.ofNormNeOne ⟨a, norm_pos_iff.mp ht, ht'.ne⟩
  have : CompleteSpace A := S.isClosed_topologicalClosure.isComplete.completeSpace_coe
  have : IsUltrametricDist A := IsUltrametricDist.subtype (· ∈ A)
  let L := algebraicClosure A K
  obtain ⟨v, hv, hve⟩ := extend_algebraic (A := A) (L := L) (fun _ => rfl) u hu
  have hj : Isometry L.val.toRingHom := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  obtain ⟨g, hg, hge⟩ := extend_iso L.val.toRingHom hj
    (dense_algebraics_over hd A (S.le_topologicalClosure htS)) v hv
  exact ⟨g, hg, (hge (algebraMap A L a)).trans ((hve a).trans (hue ⟨t, htS⟩))⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
/-- An equal-norm substitution of the Laurent series parameter extends
to an isometric endomorphism of the completed algebraic closure. -/
theorem exists_substitution (t x : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hx : ‖x‖ = ‖t‖) (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z}) :
    ∃ f : K →+* K, Isometry f ∧ f t = x := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  obtain ⟨f, hf, hft⟩ := substitution_rat (ZMod p) t x ht ht' hx
  obtain ⟨g, hg, hgt⟩ := extend_subfield (ZMod p)⟮t⟯.toSubfield t
    (mem_adjoin_simple_self (ZMod p) t) ht ht' hd f hf
  exact ⟨g, hg, hgt.trans hft⟩

end ScottishBookTame
