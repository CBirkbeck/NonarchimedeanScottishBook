module

public import LocalPerfectoid.Questions.Q36.FiniteTests

/-!
# Unrestricted continuous substitution

The argument of Shared/TameEmbed adapted to different parameter norms.
The exponent rescales the target absolute value. We keep the original
topology throughout the two completions and the algebraic extension.
-/

public section
open Polynomial IntermediateField

namespace ScottishBookTame.PowerSubstitution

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


private theorem scale_max (x y : K) {c : ℝ} (hc : 0 < c) :
    ‖x + y‖ ^ c ≤ max (‖x‖ ^ c) (‖y‖ ^ c) := by
  apply (Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x y) hc.le).trans
  rcases le_total ‖x‖ ‖y‖ with h|h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

private noncomputable def scaled {c : ℝ} (hc : 0 < c) : AbsoluteValue K ℝ where
  toFun x := ‖x‖ ^ c
  map_mul' x y := by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by
    by_cases h : x = 0
    · simp [h, Real.zero_rpow hc.ne']
    · exact iff_of_false (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _).ne' h
  add_le' x y := (scale_max x y hc).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)))

variable {c : ℝ} (hc : 0 < c)
include hc
/-- Horner induction detects the leading term of smallest degree. -/
private theorem norm_aeval_small {t x : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hx : ‖x‖ ^ c = ‖t‖) (f : F[X]) :
    ‖aeval x f‖ ^ c = ‖aeval t f‖ ∧ ‖aeval t f‖ ≤ 1 ∧
    (f.coeff 0 = 0 → ‖aeval t f‖ < 1) ∧ (f ≠ 0 → 0 < ‖aeval t f‖) := by
  induction f using Polynomial.recOnHorner with
  | M0 => simp [Real.zero_rpow hc.ne']
  | MC f a hf ha ih =>
    have h1 := ih.2.2.1 hf
    have h2 : ‖aeval x f‖ < 1 := by
      rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one hc, Real.one_rpow]
      exact ih.1.trans_lt h1
    have hcoeff := coeff_norm (K := K) ha
    rw [map_add, map_add, aeval_C, aeval_C,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h2.trans_eq hcoeff.symm).ne,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h1.trans_eq hcoeff.symm).ne,
      hcoeff, max_eq_right h1.le, max_eq_right h2.le]
    simp [hf, ha]
  | MX f hf ih =>
    have hlt : ‖aeval t f‖ * ‖t‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left ht.le ih.2.1) ht'
    rw [map_mul, map_mul, aeval_X, aeval_X, norm_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hx, ih.1]
    exact ⟨rfl, hlt.le, fun _ => hlt, fun _ => mul_pos (ih.2.2.2 hf) ht⟩

omit hc in
private theorem transcendental_of_small (F : Type) [Field F] [Fintype F] [Algebra F K]
    {t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) : Transcendental F t := by
  rintro ⟨f, hf, he⟩
  exact (norm_pos_iff.mp ((norm_aeval_small one_pos ht ht' (Real.rpow_one _) f).2.2.2 hf)) he

private theorem substitution_rat (F : Type) [Field F] [Fintype F] [Algebra F K]
    (t x : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (hx : ‖x‖ ^ c = ‖t‖) :
    ∃ f : (F⟮t⟯ : IntermediateField F K) →+* K, (∀ y, ‖f y‖ ^ c = ‖y‖) ∧ f (AdjoinSimple.gen F t) = x := by
  have ht0 := transcendental_of_small F ht ht'
  have hx1 : 0 < ‖x‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _), Real.zero_rpow hc.ne'] at hx
    exact ht.ne hx
  have hx2 : ‖x‖ < 1 := by
    rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one hc, Real.one_rpow, hx]
    exact ht'
  have hx0 := transcendental_of_small F hx1 hx2
  let e := RatFunc.algEquivOfTranscendental t ht0
  let d := RatFunc.algEquivOfTranscendental x hx0
  let f := F⟮x⟯.val.toRingHom.comp ((e.symm.trans d).toRingEquiv.toRingHom)
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change ‖(d (e.symm (e z)) : K)‖ ^ c = ‖(e z : K)‖
    rw [e.symm_apply_apply]
    unfold d e
    rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply,
      norm_div, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      (norm_aeval_small hc ht ht' hx z.num).1,
      (norm_aeval_small hc ht ht' hx z.denom).1]
  · change (d (e.symm (AdjoinSimple.gen F t)) : K) = x
    unfold e d
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]


end Evaluation

variable {c : ℝ} (hc : 0 < c)
include hc

section Extension
variable {B L : Type} [NormedField B] [NormedField L]

omit [IsUltrametricDist K] in
theorem uniform (f : B →+* K) (hf : ∀ y, ‖f y‖ ^ c = ‖y‖) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  refine fun ε he ↦ ⟨ε ^ c, Real.rpow_pos_of_pos he _, ?_⟩
  intro x y h
  rw [dist_eq_norm, ← map_sub, ← Real.rpow_lt_rpow_iff (norm_nonneg _) he.le hc, hf]
  rwa [dist_eq_norm] at h

omit [IsUltrametricDist K] in
/-- Extension of a norm-scaling ring homomorphism to a completion. -/
private theorem extend_iso [CompleteSpace K] (i : B →+* L) (hi : Isometry i)
    (hd : DenseRange i) (f : B →+* K) (hf : ∀ y, ‖f y‖ ^ c = ‖y‖) :
    ∃ g : L →+* K, (∀ y, ‖g y‖ ^ c = ‖y‖) ∧ ∀ y, g (i y) = f y := by
  let g := IsDenseInducing.extendRingHom hi.isUniformInducing hd (uniform hc f hf)
  have hg : Continuous g :=
    IsDenseInducing.continuous_extendRingHom hi.isUniformInducing hd (uniform hc f hf)
  have he : ∀ y, g (i y) = f y :=
    IsDenseInducing.extendRingHom_eq hi.isUniformInducing hd (uniform hc f hf)
  refine ⟨g, ?_, he⟩
  intro z
  refine hd.induction_on (p := fun y => ‖g y‖ ^ c = ‖y‖) z
    (isClosed_eq (hg.norm.rpow_const (fun _ ↦ .inr hc.le)) continuous_norm) (fun y => ?_)
  rw [he, hf, hi.norm_map_of_map_zero (map_zero i)]

/-- Extend to an algebraic extension of a complete base. The pullback
of the target norm and the original norm are both the spectral norm. -/
private theorem extend_algebraic {A : Type} [NontriviallyNormedField A]
    [IsUltrametricDist A] [CompleteSpace A] [Algebra A L] [Algebra.IsAlgebraic A L]
    [IsAlgClosed K] (hL : ∀ a : A, ‖algebraMap A L a‖ = ‖a‖)
    (f : A →+* K) (hf : ∀ y, ‖f y‖ ^ c = ‖y‖) :
    ∃ g : L →+* K, (∀ y, ‖g y‖ ^ c = ‖y‖) ∧ ∀ a : A, g (algebraMap A L a) = f a := by
  let : Algebra A K := f.toAlgebra
  let d : L →ₐ[A] K := IsAlgClosed.lift
  let g : L →+* K := d.toRingHom
  have he : ∀ a : A, g (algebraMap A L a) = f a := fun a => d.commutes a
  refine ⟨g, ?_, he⟩
  let v := (scaled (K := K) hc).comp (f := g) g.injective
  have hv : ∀ a : A, v (algebraMap A L a) = ‖a‖ := by
    intro a
    change ‖g (algebraMap A L a)‖ ^ c = _
    rw [he, hf]
  intro y
  exact (spectralNorm_unique_field_norm_ext (f := v) hv y).trans
    (spectralNorm_unique_field_norm_ext (f := NormedField.toAbsoluteValue L) hL y).symm

end Extension

variable [CompleteSpace K] [IsAlgClosed K]

omit hc [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] in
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
    (f : S →+* K) (hf : ∀ y, ‖f y‖ ^ c = ‖y‖) :
    ∃ g : K →+* K, (∀ y, ‖g y‖ ^ c = ‖y‖) ∧ g t = f ⟨t, htS⟩ := by
  let A := S.topologicalClosure
  let i : S →+* A := Subfield.inclusion S.le_topologicalClosure
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  have hda : DenseRange i := by
    intro a
    apply closure_subtype.mpr
    have h : (S : Set K) ⊆ Subtype.val '' Set.range i :=
      fun y hy => ⟨i ⟨y, hy⟩, ⟨_, rfl⟩, rfl⟩
    exact closure_mono h a.property
  obtain ⟨u, hu, hue⟩ := extend_iso hc i hi hda f hf
  let a : A := i ⟨t, htS⟩
  let : NontriviallyNormedField A :=
    NontriviallyNormedField.ofNormNeOne ⟨a, norm_pos_iff.mp ht, ht'.ne⟩
  have : CompleteSpace A := S.isClosed_topologicalClosure.isComplete.completeSpace_coe
  have : IsUltrametricDist A := IsUltrametricDist.subtype (· ∈ A)
  let L := algebraicClosure A K
  obtain ⟨v, hv, hve⟩ := extend_algebraic hc (A := A) (L := L) (fun _ => rfl) u hu
  have hj : Isometry L.val.toRingHom := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  obtain ⟨g, hg, hge⟩ := extend_iso hc L.val.toRingHom hj
    (dense_algebraics_over hd A (S.le_topologicalClosure htS)) v hv
  exact ⟨g, hg, (hge (algebraMap A L a)).trans ((hve a).trans (hue ⟨t, htS⟩))⟩


variable (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
theorem scaled_substitution (t x : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hx : ‖x‖ ^ c = ‖t‖) (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z}) :
    ∃ f : K →+* K, (∀ y, ‖f y‖ ^ c = ‖y‖) ∧ f t = x := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  obtain ⟨f, hf, hft⟩ := substitution_rat hc (ZMod p) t x ht ht' hx
  obtain ⟨g, hg, hgt⟩ := extend_subfield hc (ZMod p)⟮t⟯.toSubfield t
    (mem_adjoin_simple_self (ZMod p) t) ht ht' hd f hf
  exact ⟨g, hg, hgt.trans hft⟩

omit hc in
include p in
/-- Every point of the punctured open disc is a continuous parameter. -/
theorem exists_continuous (t x : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hx : 0 < ‖x‖) (hx' : ‖x‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z}) :
    ∃ f : K →+* K, Continuous f ∧ f t = x := by
  have hneg := Real.log_neg hx hx'
  have hpos := div_pos_of_neg_of_neg (Real.log_neg ht ht') hneg
  have h : ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖x‖) = ‖t‖ := by
    rw [Real.rpow_def_of_pos hx, mul_div_cancel₀ _ hneg.ne, Real.exp_log ht]
  obtain ⟨f, hf, he⟩ := scaled_substitution hpos p t x ht ht' h hd
  exact ⟨f, (uniform hpos f hf).continuous, he⟩

end ScottishBookTame.PowerSubstitution
