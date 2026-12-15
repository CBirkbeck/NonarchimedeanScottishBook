module

public import LocalPerfectoid.Questions.Q30.ThirtyFlat
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm

/-!
# Exactness of radial cuts with additional Tate variables

Glue coefficients using the isometry of the diagonal. Lift differences with a single
uniform estimate, so the lifts of null families are again null families. Neither operation
costs any additional factor in Gauss norm, independently of the number of variables.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Patching

open TauCeti.Huber Filter Topology

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B] [NormedCommRing C]
  [NormedCommRing D] [IsUltrametricDist A] [IsUltrametricDist B] [IsUltrametricDist C]
  [IsUltrametricDist D]

namespace Restricted

abbrev Series (n : ℕ) (A : Type) [NormedCommRing A] [IsUltrametricDist A] :=
  ↥(restrictedMvPowerSeriesSubring n A)

variable {n : ℕ}

def entry (x : Series n A) (i : Fin n →₀ ℕ) : A := MvPowerSeries.coeff i x.val

theorem ext {x y : Series n A} (h : ∀ i, entry x i = entry y i) : x = y :=
  Subtype.ext (MvPowerSeries.ext h)

theorem null (x : Series n A) : Tendsto (entry x) cofinite (𝓝 0) :=
  isRestricted_iff_coeff.mp (mem_restrictedMvPowerSeriesSubring.mp x.property)

def ofCoeff (v : (Fin n →₀ ℕ) → A) (hv : Tendsto v cofinite (𝓝 0)) : Series n A :=
  ⟨(show MvPowerSeries (Fin n) A from v),
    mem_restrictedMvPowerSeriesSubring.mpr (isRestricted_iff_coeff.mpr hv)⟩

@[simp] theorem entry_ofCoeff (v : (Fin n →₀ ℕ) → A) (hv : Tendsto v cofinite (𝓝 0))
    (i : Fin n →₀ ℕ) : entry (ofCoeff v hv) i = v i := rfl

@[simp] theorem entry_sub (x y : Series n A) (i : Fin n →₀ ℕ) :
    entry (x - y) i = entry x i - entry y i :=
  map_sub (MvPowerSeries.coeff i) x.val y.val

/-- Restriction to the subring of series whose coefficients tend to zero. -/
def map (n : ℕ) (f : A →+* B) (hf : Continuous f) : Series n A →+* Series n B :=
  ((MvPowerSeries.map f).comp (restrictedMvPowerSeriesSubring n A).subtype).codRestrict
    (restrictedMvPowerSeriesSubring n B) fun x =>
      mem_restrictedMvPowerSeriesSubring.mpr
        (IsRestricted.map hf.continuousAt (map_zero f)
          (mem_restrictedMvPowerSeriesSubring.mp x.property))

@[simp] theorem entry_map (f : A →+* B) (hf : Continuous f) (x : Series n A)
    (i : Fin n →₀ ℕ) : entry (map n f hf x) i = f (entry x i) := rfl

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D} {M : ℝ}

omit [IsUltrametricDist A] [IsUltrametricDist B] [IsUltrametricDist C] in
theorem diag_norm (hi : Isometry (fun a => (l a, r a))) (x : A) :
    ‖x‖ = max ‖l x‖ ‖r x‖ := by
  simpa [Prod.dist_eq] using (hi.dist_eq x 0).symm

/-- Pointwise bounds survive lifting, even at zero coefficients. -/
theorem lift (hp : Continuous p) (hq : Continuous q)
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖)
    (d : Series n D) :
    ∃ b c, map n p hp b - map n q hq c = d ∧
      (∀ i, ‖entry b i‖ ≤ M * ‖entry d i‖) ∧ (∀ i, ‖entry c i‖ ≤ M * ‖entry d i‖) := by
  choose v w hv hv' hw' using fun i => hd (entry d i)
  have ht : Tendsto (fun i => M * ‖entry d i‖) cofinite (𝓝 0) := by
    simpa using ((null d).norm.const_mul M)
  refine ⟨ofCoeff v (squeeze_zero_norm hv' ht), ofCoeff w (squeeze_zero_norm hw' ht),
    ext fun i => ?_, hv', hw'⟩
  simpa using hv i

end Restricted

open Restricted

/-- Exactness on arbitrary finite-variable restricted series. -/
theorem Cut.restricted {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (H : Cut l r p q) (n : ℕ)
    (hl : Continuous l) (hr : Continuous r) (hp : Continuous p) (hq : Continuous q)
    (hi : Isometry (fun a => (l a, r a))) {M : ℝ}
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖) :
    Cut (map n l hl) (map n r hr) (map n p hp) (map n q hq) where
  comm x := Restricted.ext fun i => by simp [H.comm]
  sep x y hx hy := Restricted.ext fun i => H.sep _ _
    (by simpa using congrArg (fun z => entry z i) hx)
    (by simpa using congrArg (fun z => entry z i) hy)
  glue b c h := by
    choose v hv hv' using fun i => H.glue (entry b i) (entry c i)
      (by simpa using congrArg (fun z => entry z i) h)
    have ht : Tendsto v cofinite (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [diag_norm hi, hv, hv']
      simpa using ((Restricted.null b).norm.max (Restricted.null c).norm)
    exact ⟨ofCoeff v ht, Restricted.ext hv, Restricted.ext hv'⟩
  diff d := by
    obtain ⟨b, c, he, _⟩ := Restricted.lift hp hq hd d
    exact ⟨b, c, he⟩

/-- Transport a cut along compatible changes of rings. -/
theorem Cut.congr {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : Type}
    [CommRing A₀] [CommRing B₀] [CommRing C₀] [CommRing D₀]
    [CommRing A₁] [CommRing B₁] [CommRing C₁] [CommRing D₁]
    {l : A₀ →+* B₀} {r : A₀ →+* C₀} {p : B₀ →+* D₀} {q : C₀ →+* D₀}
    (H : Cut l r p q)
    (a : A₀ ≃+* A₁) (b : B₀ ≃+* B₁) (c : C₀ ≃+* C₁) (d : D₀ ≃+* D₁)
    {l' : A₁ →+* B₁} {r' : A₁ →+* C₁} {p' : B₁ →+* D₁} {q' : C₁ →+* D₁}
    (hl : ∀ x, l' (a x) = b (l x)) (hr : ∀ x, r' (a x) = c (r x))
    (hp : ∀ x, p' (b x) = d (p x)) (hq : ∀ x, q' (c x) = d (q x)) :
    Cut l' r' p' q' where
  comm x := by
    obtain ⟨x, rfl⟩ := a.surjective x
    rw [hl, hr, hp, hq, H.comm]
  sep x y h k := by
    obtain ⟨x, rfl⟩ := a.surjective x
    obtain ⟨y, rfl⟩ := a.surjective y
    rw [hl, hl] at h
    rw [hr, hr] at k
    exact congrArg a (H.sep _ _ (b.injective h) (c.injective k))
  glue y z h := by
    obtain ⟨y, rfl⟩ := b.surjective y
    obtain ⟨z, rfl⟩ := c.surjective z
    rw [hp, hq] at h
    obtain ⟨x, hx, hx'⟩ := H.glue y z (d.injective h)
    exact ⟨a x, by rw [hl, hx], by rw [hr, hx']⟩
  diff w := by
    obtain ⟨w, rfl⟩ := d.surjective w
    obtain ⟨y, z, h⟩ := H.diff w
    exact ⟨b y, c z, by rw [hp, hq, ← map_sub, h]⟩

namespace Restricted

abbrev Gauss (n : ℕ) (A : Type) [NormedCommRing A] [IsUltrametricDist A] :=
  ↥(MvPowerSeries.IsRestricted.subring (R := A) (fun _ : Fin n => 1))

variable {n : ℕ}

theorem eq_gauss : restrictedMvPowerSeriesSubring n A =
    MvPowerSeries.IsRestricted.subring (R := A) (fun _ : Fin n => 1) := by
  rw [← weightedRestrictedSubring_eq_isRestricted_subring, weightedRestrictedSubring_one_weight]

/-- Use the standard Gauss norm, with the original Huber subring as source. -/
def gaussEquiv : Series n A ≃+* Gauss n A := RingEquiv.subringCongr eq_gauss

@[simp] theorem coe_gaussEquiv (x : Series n A) : (gaussEquiv x).val = x.val :=
  RingEquiv.coe_subringCongr_apply eq_gauss x

theorem entry_le (x : Series n A) (i : Fin n →₀ ℕ) : ‖entry x i‖ ≤ ‖gaussEquiv x‖ := by
  simpa only [entry, coe_gaussEquiv] using MvPowerSeries.norm_coeff_le_norm (gaussEquiv x) i

theorem gauss_le {x : Series n A} {s : ℝ} (h : ∀ i, ‖entry x i‖ ≤ s) : ‖gaussEquiv x‖ ≤ s := by
  obtain ⟨i, hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm (gaussEquiv x)
  rw [← hi, coe_gaussEquiv]
  exact h i

/-- Coefficientwise map on the Gauss-normed model. -/
def gaussMap (n : ℕ) (f : A →+* B) (hf : Continuous f) : Gauss n A →+* Gauss n B :=
  gaussEquiv.toRingHom.comp ((map n f hf).comp gaussEquiv.symm.toRingHom)

@[simp] theorem gaussMap_apply (f : A →+* B) (hf : Continuous f) (x : Series n A) :
    gaussMap n f hf (gaussEquiv x) = gaussEquiv (map n f hf x) := by
  simp [gaussMap]

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D} {M : ℝ}

/-- The isometric embedding persists for the Gauss norm. -/
theorem gauss_isometry (n : ℕ) (hl : Continuous l) (hr : Continuous r)
    (hi : Isometry (fun a => (l a, r a))) :
    Isometry (fun x => (gaussMap n l hl x, gaussMap n r hr x)) := by
  apply (AddMonoidHomClass.isometry_iff_norm ((gaussMap n l hl).prod (gaussMap n r hr))).mpr
  intro x
  obtain ⟨x, rfl⟩ := gaussEquiv.surjective x
  change ‖(gaussMap n l hl (gaussEquiv x), gaussMap n r hr (gaussEquiv x))‖ = ‖gaussEquiv x‖
  rw [Prod.norm_def, gaussMap_apply, gaussMap_apply]
  refine le_antisymm (max_le (gauss_le fun i => ?_) (gauss_le fun i => ?_))
    (gauss_le fun i => ?_)
  · rw [entry_map]
    exact (le_max_left _ _).trans ((diag_norm hi _).symm.le.trans (entry_le x i))
  · rw [entry_map]
    exact (le_max_right _ _).trans ((diag_norm hi _).symm.le.trans (entry_le x i))
  · rw [diag_norm hi]
    simpa only [entry_map] using max_le_max (entry_le (map n l hl x) i) (entry_le (map n r hr x) i)

/-- A Gauss-norm lifting estimate with the original constant. -/
theorem gauss_lift (n : ℕ) (hp : Continuous p) (hq : Continuous q) (hM : 0 ≤ M)
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖)
    (d : Gauss n D) :
    ∃ b c, gaussMap n p hp b - gaussMap n q hq c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖ := by
  obtain ⟨d, rfl⟩ := gaussEquiv.surjective d
  obtain ⟨b, c, h, hb, hc⟩ := lift hp hq hd d
  exact ⟨gaussEquiv b, gaussEquiv c, by rw [gaussMap_apply, gaussMap_apply, ← map_sub, h],
    gauss_le fun i => (hb i).trans (mul_le_mul_of_nonneg_left (entry_le d i) hM),
    gauss_le fun i => (hc i).trans (mul_le_mul_of_nonneg_left (entry_le d i) hM)⟩

end Restricted

theorem Cut.gauss {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (H : Cut l r p q) (n : ℕ)
    (hl : Continuous l) (hr : Continuous r) (hp : Continuous p) (hq : Continuous q)
    (hi : Isometry (fun a => (l a, r a))) {M : ℝ}
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖) :
    Cut (gaussMap n l hl) (gaussMap n r hr) (gaussMap n p hp) (gaussMap n q hq) :=
  (H.restricted n hl hr hp hq hi hd).congr gaussEquiv gaussEquiv gaussEquiv gaussEquiv
    (gaussMap_apply l hl) (gaussMap_apply r hr) (gaussMap_apply p hp) (gaussMap_apply q hq)

namespace Restricted

abbrev HuberSeries (n : ℕ) (A : Type) [NormedCommRing A] [IsUltrametricDist A] :=
  ↥(weightedRestrictedSubring (fun _ : Fin n => ({1} : Set A)) isWeightFamily_one_weight)

variable {n : ℕ}

/-- Tau Ceti's trivial-weight Huber presentation of the restricted series subring. -/
def huberEquiv : Series n A ≃+* HuberSeries n A :=
  RingEquiv.subringCongr weightedRestrictedSubring_one_weight.symm

@[simp] theorem coe_huberEquiv (x : Series n A) : (huberEquiv x).val = x.val :=
  RingEquiv.coe_subringCongr_apply weightedRestrictedSubring_one_weight.symm x

/-- Tau Ceti's map in the trivial-weight topology. -/
abbrev huberMap (n : ℕ) (f : A →+* B) (hf : Continuous f) :
    HuberSeries n A →+* HuberSeries n B :=
  weightedMap hf isWeightFamily_one_weight isWeightFamily_one_weight (fun _ => by simp)

theorem huberMap_apply (f : A →+* B) (hf : Continuous f) (x : Series n A) :
    huberMap n f hf (huberEquiv x) = huberEquiv (map n f hf x) := by
  apply Subtype.ext
  rw [coe_huberEquiv, huberMap, coe_weightedMap, coe_huberEquiv]
  rfl

theorem gaussMap_coe (f : A →+* B) (hf : Continuous f) (x : Gauss n A) :
    (gaussMap n f hf x).val = MvPowerSeries.map f x.val := by
  obtain ⟨x, rfl⟩ := gaussEquiv.surjective x
  rw [gaussMap_apply, coe_gaussEquiv, coe_gaussEquiv]
  rfl

theorem gaussMap_huber (f : A →+* B) (hf : Continuous f) (x : HuberSeries n A) :
    gaussMap n f hf (restrictedMvPowerSeriesGaussEquiv x) =
      restrictedMvPowerSeriesGaussEquiv (huberMap n f hf x) := by
  apply Subtype.ext
  rw [gaussMap_coe, coe_restrictedMvPowerSeriesGaussEquiv, coe_restrictedMvPowerSeriesGaussEquiv,
    huberMap, coe_weightedMap]

theorem continuous_gaussMap (n : ℕ) (f : A →+* B) (hf : Continuous f) :
    Continuous (gaussMap n f hf) := by
  have hw : Continuous (huberMap n f hf) := continuous_weightedMap _ _ _ _
  have he : (gaussMap n f hf : Gauss n A → Gauss n B) =
      restrictedMvPowerSeriesGaussEquiv ∘ (huberMap n f hf) ∘
        restrictedMvPowerSeriesGaussEquiv.symm := by
    funext x
    simp only [Function.comp_apply, ← gaussMap_huber, RingEquiv.apply_symm_apply]
  rw [he]
  exact continuous_restrictedMvPowerSeriesGaussEquiv.comp
    (hw.comp continuous_restrictedMvPowerSeriesGaussEquiv_symm)

/-- The induced map on the completion used in strong noetherianity. -/
abbrev completedMap (n : ℕ) (f : A →+* B) (hf : Continuous f) :
    restrictedMvPowerSeriesCompletion n A →+* restrictedMvPowerSeriesCompletion n B :=
  weightedMapCompletion hf isWeightFamily_one_weight isWeightFamily_one_weight (fun _ => by simp)

theorem completedMap_apply [CompleteSpace A] [CompleteSpace B]
    (f : A →+* B) (hf : Continuous f) (x : HuberSeries n A) :
    completedMap n f hf ((restrictedMvPowerSeriesCompletionEquiv n A).symm x) =
      (restrictedMvPowerSeriesCompletionEquiv n B).symm (huberMap n f hf x) := by
  rw [restrictedMvPowerSeriesCompletionEquiv_symm_apply,
    restrictedMvPowerSeriesCompletionEquiv_symm_apply, completedMap, weightedMapCompletion_coe]

end Restricted

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D} {M : ℝ}

/-- Exactness on the Huber restricted-series rings equipped with their trivial-weight topology. -/
theorem Cut.huber (H : Cut l r p q) (n : ℕ)
    (hl : Continuous l) (hr : Continuous r) (hp : Continuous p) (hq : Continuous q)
    (hi : Isometry (fun a => (l a, r a)))
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖) :
    Cut (huberMap n l hl) (huberMap n r hr) (huberMap n p hp) (huberMap n q hq) :=
  (H.restricted n hl hr hp hq hi hd).congr huberEquiv huberEquiv huberEquiv huberEquiv
    (huberMap_apply l hl) (huberMap_apply r hr) (huberMap_apply p hp) (huberMap_apply q hq)

/-- Exactness on the completed algebras in the definition of strong noetherianity. -/
theorem Cut.completed [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    (H : Cut l r p q) (n : ℕ)
    (hl : Continuous l) (hr : Continuous r) (hp : Continuous p) (hq : Continuous q)
    (hi : Isometry (fun a => (l a, r a)))
    (hd : ∀ d, ∃ b c, p b - q c = d ∧ ‖b‖ ≤ M * ‖d‖ ∧ ‖c‖ ≤ M * ‖d‖) :
    Cut (completedMap n l hl) (completedMap n r hr) (completedMap n p hp) (completedMap n q hq) :=
  (H.huber n hl hr hp hq hi hd).congr
    (restrictedMvPowerSeriesCompletionEquiv n A).symm
    (restrictedMvPowerSeriesCompletionEquiv n B).symm
    (restrictedMvPowerSeriesCompletionEquiv n C).symm
    (restrictedMvPowerSeriesCompletionEquiv n D).symm
    (completedMap_apply l hl) (completedMap_apply r hr)
    (completedMap_apply p hp) (completedMap_apply q hq)

end ScottishThirty.Patching
end
