module

public import LocalPerfectoid.Questions.Q32.ScalarExtension

/-! # Finite-rank approximation of the Laurent coefficient pairing

After multiplying the constant coefficient by one fixed unit of the
ambient Banach algebra, the coefficient pairing on a bounded open model
has integral values. Modulo any scalar from the contracted model that
becomes invertible in the Banach algebra, its restrictions to finitely
many second arguments can be written using a common finite family of
linear forms.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Affinoid

open Filter Topology UniformSpace ScottishThirtyTwo.Laurent

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B]
  (I : Submodule ℚ ℝ) (S : Subring (Series B I))

/-- The constant inclusion on the contracted open model. -/
def modelMap : S.comap (c I) →+* S :=
  (c I).restrict _ S (fun _ hx ↦ hx)

section Coefficients

variable [CompleteSpace B] {I}

/-- Multiplication by a monomial shifts every coefficient. -/
theorem coeff_mul_term (j i : I) (x : Series B I) (b : B) :
    coeff j (x * term i b) = coeff (j - i) x * b := by
  have hx := hasSum_proj x
  have h := (hx.mul_right (term i b)).map (coeff j) (AddMonoidHom.continuous_extension _ _)
  have h' := (hx.map (coeff (j - i)) (AddMonoidHom.continuous_extension _ _)).mul_right b
  refine h.unique (h'.congr_fun fun k ↦ ?_)
  change coeff j (term k (coeff k x) * term i b) = coeff (j - i) (term k (coeff k x)) * b
  rw [term_mul, term, term, coeff_coe, coeff_coe, cf_mono, cf_mono, ite_mul, zero_mul]
  simp only [eq_sub_iff_add_eq]

theorem coeff_mul_constant (j : I) (b : B) (x : Series B I) :
    coeff j (c I b * x) = b * coeff j x := by
  rw [mul_comm]
  change coeff j (x * term 0 b) = _
  rw [coeff_mul_term, sub_zero, mul_comm]

end Coefficients

section Scale

variable (K : Type) [NontriviallyNormedField K]

/-- Round the desired scalar norm by integral powers of a fixed field
element. The two reciprocal errors are absorbed by a single scalar. -/
private theorem scales {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : K, w ≠ 0 ∧ ‖w‖ ≤ δ ∧ ∀ i : I, ∃ u v : K, u * v = w ∧
      ‖u‖ ≤ δ * Real.exp (-i.val) ∧ ‖v‖ ≤ δ * Real.exp i.val := by
  obtain ⟨b, hb⟩ := NormedField.exists_one_lt_norm K
  have hb' := zero_lt_one.trans hb
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt K
    (lt_min zero_lt_one (div_pos hδ hb'))
  have h₁ := (lt_min_iff.mp ha').1
  have h₂ := (lt_div_iff₀ hb').mp (lt_min_iff.mp ha').2
  have h₃ : ‖a‖ ≤ δ := (le_mul_of_one_le_right ha.le hb.le).trans h₂.le
  refine ⟨a * a, mul_ne_zero (norm_pos_iff.mp ha) (norm_pos_iff.mp ha), ?_, fun i ↦ ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left ha.le h₁.le).trans h₃
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (Real.exp_pos i.val) hb
  have hp : 0 < ‖b‖ ^ n := zpow_pos hb' n
  refine ⟨a / b ^ n, a * b ^ n, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (zpow_ne_zero n (norm_pos_iff.mp hb')),
      mul_one]
  · rw [norm_div, norm_zpow, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hp (Real.exp_pos _)]
    rw [zpow_add_one₀ hb'.ne'] at hn'
    exact (mul_le_mul_of_nonneg_left hn'.le ha.le).trans (by
      rw [mul_comm _ ‖b‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂.le hp.le)
  · rw [norm_mul, norm_zpow]
    exact mul_le_mul h₃ hn hp.le hδ.le

end Scale

section Linear

variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra K B] [CompleteSpace B]

local notation "R" => S.comap (c I)
local instance : Algebra (R) S := (modelMap I S).toAlgebra

private def scaled (i : I) (a : K)
    (h : ∀ x : S, a • coeff i x.val ∈ R) : S →ₗ[R] R where
  toFun x := ⟨a • coeff i x.val, h x⟩
  map_add' x y := Subtype.ext (by simp only [Subring.coe_add, map_add, smul_add])
  map_smul' b x := by
    apply Subtype.ext
    change a • coeff i (c I b.val * x.val) = b.val * (a • coeff i x.val)
    rw [coeff_mul_constant, mul_smul_comm]

private theorem coeff_mem {ε C δ : ℝ} (hε : Metric.ball (0 : Series B I) ε ⊆ S)
    (hb : ∀ s ∈ S, ‖s‖ ≤ C) (hδ : 0 < δ) (hc : δ * C < ε)
    (i : I) (a : K) (ha : ‖a‖ ≤ δ * Real.exp i.val) (x : S) :
    a • coeff i x.val ∈ R := by
  apply hε
  rw [Metric.mem_ball, dist_zero_right, norm_c, norm_smul]
  have he := proj_bound i x.val
  change ‖term i (coeff i x.val)‖ ≤ _ at he
  rw [norm_term] at he
  refine (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt ?_
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact (mul_le_mul_of_nonneg_left (he.trans (hb _ x.property)) hδ.le).trans_lt hc

private theorem small_factor {r C : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ * C < r := by
  have hm : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (div_pos hr hm)
  exact ⟨δ, hδ, (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans_lt
    ((lt_div_iff₀ hm).mp hδ')⟩

/-- Approximate all second arguments while the first ranges over
the entire bounded model. -/
private theorem truncate (C : ℝ) (hb : ∀ s ∈ S, ‖s‖ ≤ C) (F : Finset S)
    (V : Set (Series B I)) (hV : V ∈ 𝓝 0) :
    ∃ t : Finset I, ∀ (a z : S), z ∈ F → a.val * (z.val - ∑ i ∈ t, proj i z.val) ∈ V := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hc⟩ := small_factor (C := C) hr
  have h : ∀ᶠ t : Finset I in atTop, ∀ z ∈ F, ‖z.val - ∑ i ∈ t, proj i z.val‖ < δ := by
    refine (Finset.eventually_all F).mpr fun z _ ↦ ?_
    have hh := Metric.tendsto_nhds.mp (hasSum_proj z.val) δ hδ
    exact hh.mono fun t ht ↦ by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨t, ht⟩ := h.exists
  refine ⟨t, fun a z hz ↦ hr' ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  apply (norm_mul_le _ _).trans_lt
  rw [mul_comm]
  exact (mul_le_mul (ht z hz).le (hb _ a.property) (norm_nonneg _) hδ.le).trans_lt hc

private theorem scalar_trunc (F : Finset S) (w : K) (d : R) (hd : IsUnit (d : B))
    (C : ℝ) (ho : IsOpen (S : Set (Series B I))) (hb : ∀ s ∈ S, ‖s‖ ≤ C) :
    ∃ t : Finset I, ∀ (a z : S), z ∈ F → ∃ b : R,
      w • coeff 0 (a.val * z.val) -
      ∑ i ∈ t, w • (coeff (-i) a.val * coeff i z.val) = d.val * b.val := by
  let J (x : Series B I) := c I ((↑hd.unit⁻¹ : B) * (w • coeff 0 x))
  have hj : Continuous J := (c_cont I).comp
    (continuous_const.mul (continuous_const.smul (AddMonoidHom.continuous_extension _ _)))
  have hV : J ⁻¹' (S : Set (Series B I)) ∈ 𝓝 0 :=
    (ho.preimage hj).mem_nhds (by simp [J])
  obtain ⟨t, ht⟩ := truncate I S C hb F _ hV
  refine ⟨t, fun a z hz ↦ ?_⟩
  let x := a.val * (z.val - ∑ i ∈ t, proj i z.val)
  refine ⟨⟨(↑hd.unit⁻¹ : B) * (w • coeff 0 x), ht a z hz⟩, ?_⟩
  change _ = (hd.unit : B) * ((↑hd.unit⁻¹ : B) * (w • coeff 0 x))
  rw [Units.mul_inv_cancel_left]
  unfold x
  rw [mul_sub, map_sub, smul_sub, Finset.mul_sum, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w • _ = w • coeff 0 (a.val * term i (coeff i z.val))
  rw [coeff_mul_term, zero_sub]

end Linear

/-- On an arbitrary bounded open model of the Laurent extension, the
constant coefficient times a fixed ambient unit gives an integral linear
form. Its associated pairing admits finite-rank approximation modulo
every ambient unit of the contracted model, simultaneously in finitely
many second arguments and uniformly in the first. -/
theorem finite_pairing (K : Type) [NontriviallyNormedField K]
    {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
    (I : Submodule ℚ ℝ) (S : Subring (Series B I)) (C : ℝ)
    (ho : IsOpen (S : Set (Series B I))) (hb : ∀ s ∈ S, ‖s‖ ≤ C) :
    let R := S.comap (c I)
    letI := (modelMap I S).toAlgebra
    ∃ w : R, IsUnit (w : B) ∧ ∃ L : S →ₗ[R] R, L 1 = w ∧
      ∀ (F : Finset S) (d : R), IsUnit (d : B) →
        ∃ (ι : Type) (_ : Fintype ι) (P Q : ι → S →ₗ[R] R),
          ∀ (a z : S), z ∈ F → d ∣ L (a * z) - ∑ i, P i a * Q i z := by
  let R := S.comap (c I)
  let := (modelMap I S).toAlgebra
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ (S.zero_mem)
  obtain ⟨δ, hδ, hc⟩ := small_factor (C := C) hε
  obtain ⟨w, hw, hδw, hscale⟩ := scales I K hδ
  choose u v huv hu hv using hscale
  let L : S →ₗ[R] R := scaled I S 0 w (coeff_mem I S hball hb hδ hc 0 w (by simpa using hδw))
  refine ⟨L 1, ?_, L, rfl, ?_⟩
  · change IsUnit (w • coeff (0 : I) (↑(mono (0 : I) (1 : B)) : Series B I))
    rw [coeff_coe, cf_mono, ite_eq_left rfl, Algebra.smul_def, mul_one]
    exact (isUnit_iff_ne_zero.mpr hw).map (algebraMap K B)
  intro F d hd
  obtain ⟨t, ht⟩ := scalar_trunc I S F w d hd C ho hb
  let P (i : I) : S →ₗ[R] R := scaled I S (-i) (u i)
    (coeff_mem I S hball hb hδ hc _ _ (by rw [Submodule.coe_neg]; exact hu i))
  let Q (i : I) : S →ₗ[R] R := scaled I S i (v i)
    (coeff_mem I S hball hb hδ hc _ _ (hv i))
  refine ⟨↥t, inferInstance, fun i ↦ P i.val, fun i ↦ Q i.val, ?_⟩
  intro a z hz
  obtain ⟨b, hb'⟩ := ht a z hz
  refine ⟨b, Subtype.ext ?_⟩
  rw [Finset.sum_coe_sort t (fun i ↦ P i a * Q i z)]
  change R.subtype (L (a * z) - ∑ i ∈ t, P i a * Q i z) = d.val * b.val
  rw [map_sub, map_sum, ← hb']
  have he (i : I) : R.subtype (P i a * Q i z) =
      w • (coeff (-i) a.val * coeff i z.val) := by
    change (u i • coeff (-i) a.val) * (v i • coeff i z.val) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, huv]
  simp only [he]
  rfl

end ScottishThirtyNine.Charts.Affinoid
end
