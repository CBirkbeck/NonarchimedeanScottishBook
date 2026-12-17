module
public import LocalPerfectoid.Questions.Q32.Laurent
/-! # Weighted series as the completion of the Laurent polynomials -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] {I : Submodule ℚ ℝ}

abbrev Series (A : Type) [NormedCommRing A] [IsUltrametricDist A] (I : Submodule ℚ ℝ) :=
  Completion (Poly A I)

instance series_ultra : IsUltrametricDist (Series A I) := by
  apply isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
  exact norm_add_le_max a b

def c (I : Submodule ℚ ℝ) : A →+* Series A I :=
  Completion.coeRingHom.comp (show A →+* Poly A I from AddMonoidAlgebra.singleZeroRingHom)
def term (i : I) (a : A) : Series A I := ↑(mono i a)
def Z (A : Type) [NormedCommRing A] [IsUltrametricDist A] (i : I) : Series A I := term i 1
theorem term_mul (i j : I) (a b : A) : term i a * term j b = term (i + j) (a * b) := by
  unfold term
  rw [← Completion.coe_mul, mono_mul]
theorem c_Z (i : I) (a : A) : c I a * Z A i = term i a := by
  change term (0 : I) a * term i 1 = _
  rw [term_mul, zero_add, mul_one]
theorem norm_term (i : I) (a : A) : ‖term i a‖ = ‖a‖ * Real.exp i.val :=
  (Completion.norm_coe _).trans (norm_mono _ _)
theorem norm_c (I : Submodule ℚ ℝ) (a : A) : ‖c I a‖ = ‖a‖ := by
  change ‖term (0 : I) a‖ = _
  simp [norm_term]

def extract (i : I) : Poly A I →+ A where
  toFun x := cf x i
  map_zero' := cf_zero i
  map_add' x y := cf_add x y i

theorem extract_cont (i : I) : Continuous (extract (A := A) i) := by
  apply AddMonoidHomClass.continuous_of_bound _ (Real.exp i.val)⁻¹
  intro x
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact term_le x i

variable [CompleteSpace A]
def coeff (i : I) : Series A I →+ A := (extract i).extension (extract_cont i)
theorem coeff_coe (i : I) (x : Poly A I) : coeff i (↑x : Series A I) = cf x i :=
  AddMonoidHom.extension_coe _ _ x

def proj (i : I) : Series A I →+ Series A I where
  toFun x := term i (coeff i x)
  map_zero' := by simp [term, mono_zero]
  map_add' x y := by simp only [map_add, term, mono_add, Completion.coe_add]

theorem proj_bound (i : I) (x : Series A I) : ‖proj i x‖ ≤ ‖x‖ := by
  change ‖term i (coeff i x)‖ ≤ _
  rw [norm_term]
  have hc : Continuous (coeff (A := A) i) := AddMonoidHom.continuous_extension _ _
  refine Completion.induction_on x (isClosed_le (hc.norm.mul continuous_const) continuous_norm) ?_
  intro y
  rw [coeff_coe, Completion.norm_coe]
  exact term_le y i

theorem proj_poly (y : Poly A I) (s : Finset I) (hs : (cf y).support ⊆ s) :
    ∑ i ∈ s, proj i (↑y : Series A I) = ↑y := by
  have he : ∑ i ∈ (cf y).support, mono i (cf y i) = y := by
    change (cf y).sum mono = y
    exact AddMonoidAlgebra.sum_coeff_single (R := A) (M := ↥I) y
  have hf : ∑ i ∈ s, mono i (cf y i) = y := by
    refine (Finset.sum_subset hs ?_).symm.trans he
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, mono_zero]
  change ∑ i ∈ s, term i (coeff i (↑y : Series A I)) = _
  simp only [coeff_coe, term]
  exact (map_sum (Completion.coeRingHom : Poly A I →+* Series A I)
    (fun i ↦ mono i (cf y i)) s).symm.trans (congrArg _ hf)

theorem hasSum_proj (x : Series A I) : HasSum (fun i ↦ proj i x) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x ε hε
  change dist x (y : Series A I) < ε at hy
  rw [dist_eq_norm] at hy
  filter_upwards [eventually_ge_atTop (cf y).support] with s hs
  have hsum : ‖∑ i ∈ s, proj i (x - (↑y : Series A I))‖ ≤ ‖x - (↑y : Series A I)‖ :=
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ ↦ proj_bound i _)
  simp only [map_sub, Finset.sum_sub_distrib, proj_poly y s hs] at hsum
  exact (IsUltrametricDist.dist_triangle_max (∑ i ∈ s, proj i x) (↑y : Series A I) x).trans_lt
    (max_lt (by rw [dist_eq_norm]; exact hsum.trans_lt hy) (by rwa [dist_comm, dist_eq_norm]))

def expansion [NormOneClass A] (I : Submodule ℚ ℝ) :
    Weighted.Expansion (c I) (Z A) where
  zero := Completion.coe_one (Poly A I)
  add i j := by unfold Z; rw [term_mul, one_mul]
  norm a i := by rw [c_Z, norm_term, Z, norm_term, norm_one, one_mul]
  proj := proj
  bound := proj_bound
  same i a := by
    rw [c_Z]
    change term i (coeff i (↑(mono i a) : Series A I)) = _
    rw [coeff_coe, cf_mono, ite_eq_left rfl]
  other i j a h := by
    rw [c_Z]
    change term j (coeff j (↑(mono i a) : Series A I)) = _
    rw [coeff_coe, cf_mono, ite_eq_right h, term, mono_zero, Completion.coe_zero]
  expansion x := by
    refine ⟨fun i ↦ coeff i x, ?_⟩
    simp only [c_Z]
    exact hasSum_proj x

end ScottishThirtyTwo.Laurent
end
