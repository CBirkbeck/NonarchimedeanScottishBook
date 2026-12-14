module
public import LocalPerfectoid.Questions.Q32.ScalarExtension
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

/-! # Strictifying a Banach quotient by lifting its series one term at a time -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology
open TauCeti TauCeti.Huber TauCeti.Perfectoid
variable {A B K : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B] {I : Submodule ℚ ℝ}
    [NontriviallyNormedField K] [IsUltrametricDist K]
open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable [CompleteSpace A] [CompleteSpace B] [CompleteSpace K]

theorem onto (g : B →+* Series A I) (hg : Continuous g) {C : ℝ}
    (h : ∀ i : I, ∀ a : A, ∃ b, g b = term i a ∧ ‖b‖ ≤ C * ‖term i a‖) :
    Function.Surjective g := by
  intro x
  choose b hb hle using fun i ↦ h i (coeff i x)
  have ht := (hasSum_proj x).summable.tendsto_cofinite_zero
  have hs : Summable b := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    exact squeeze_zero_norm hle (by simpa only [norm_zero,mul_zero] using! ht.norm.const_mul C)
  refine ⟨∑' i, b i,(hs.hasSum.map g hg).unique ?_⟩
  exact (hasSum_proj x).congr_fun (fun i ↦ hb i)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem lift_onto [NormedAlgebra K A] [NormedAlgebra K B]
    (π : A →ₐ[K] B) (hc : Continuous π) (hs : Function.Surjective π)
    (I : Submodule ℚ ℝ) (hb : Bdd π.toRingHom) : Function.Surjective (extend I hb) := by
  let u : A →L[K] B := ⟨π.toLinearMap,hc⟩
  obtain ⟨C,_,h⟩ := u.exists_preimage_norm_le hs
  apply onto _ (extend_cont I hb) (C := C)
  intro i b
  obtain ⟨a,ha,hl⟩ := h b
  refine ⟨term i a,?_,?_⟩
  · rw [extend_term]; exact congrArg (term i) ha
  rw [norm_term,norm_term,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le

abbrev Disc (K : Type) [NormedCommRing K] [IsUltrametricDist K] {n : ℕ} (r : Fin n → ℝ) :=
  _root_.MvPowerSeries.IsRestricted.subring (R := K) r

omit [CompleteSpace K] in
theorem real_powers (h : IsCompl (valueSpace K) I) {r : ℝ} (hr : 0 < r) :
    letI := field h.disjoint
    ∃ n : ℕ, 0 < n ∧ ∃ a : (Series K I)ˣ, r^n = ‖(a : Series K I)‖ := by
  let := field h.disjoint
  obtain ⟨n,hn,i,a,ha⟩ := represents h hr
  rw [← norm_term] at ha
  exact ⟨n,hn,Units.mk0 _ (norm_pos_iff.mp (ha ▸ pow_pos hr n : 0 < ‖term i a‖)),ha⟩

variable {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
set_option maxHeartbeats 1800000 in
theorem strict_disc (h : IsCompl (valueSpace K) I) :
    letI := field h.disjoint
    letI := over h.disjoint (Disc K r)
    IsAffinoidAlgebra (Series K I) (Series (Disc K r) I) := by
  let := field h.disjoint
  let := over h.disjoint (Disc K r)
  let L := Series K I
  let P := Disc K r
  let D := Series (Disc K r) I
  let X₀ (i : Fin n) : P := ⟨X i,isRestricted_X r i⟩
  let X₁ (i : Fin n) : D := c I (X₀ i)
  have hx (i : Fin n) : ‖X₁ i‖ ≤ r i := by
    rw [show X₁ i = c I (X₀ i) from rfl,norm_c]
    exact (norm_X (R := K) (c := r) i).le
  let φ := algebraMap L D
  have hφ (a : L) : ‖φ a‖ ≤ ‖a‖ := (norm_algebraMap' D a).le
  let e := restrictedEval₂ φ X₁ hφ hx
  have he : Continuous e := continuous_restrictedEval₂ φ X₁ hφ hx
  have hec := restrictedEval₂_algebraMap φ X₁ hφ hx
  let E : Disc L r →ₐ[L] D := { e with commutes' := hec }
  have hd : IsAffinoidAlgebra L (Disc L r) :=
    isAffinoidAlgebra_isRestricted_of_pow_eq_norm (fun i ↦ real_powers h (hr i).out)
  apply hd.of_surjective E
  have hb (a : K) : ‖c I a‖ ≤ 1 * ‖a‖ := by simp [norm_c]
  let j : P →+* Disc L r := restrictedMap (c I) hb
  have hj : Continuous j := continuous_restrictedMap _ _
  let φ₀ := (c I).comp (algebraMap K P)
  have hφ₀ (a) : ‖φ₀ a‖ ≤ ‖a‖ := by simp [φ₀,norm_c,norm_algebraMap']
  have eq : e.comp j = c I := by
    refine (eq_restrictedEval₂ φ₀ X₁ hφ₀ hx _ (he.comp hj) ?_ ?_).trans
      (eq_restrictedEval₂ φ₀ X₁ hφ₀ hx _ (c_cont _) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
    · intro a
      have hjc : j (algebraMap K P a) = algebraMap L (Disc L r) (c I a) :=
        Subtype.ext ((coe_restrictedMap (c I) hb (algebraMap K P a)).trans (map_C (c I) a))
      rw [RingHom.comp_apply,hjc]
      exact (hec _).trans (extend_c I (baseBound K P) a)
    intro i
    have hjx : j (X₀ i) = (⟨X i,isRestricted_X r i⟩ : Disc L r) := by
      exact Subtype.ext ((coe_restrictedMap (c I) hb (X₀ i)).trans (map_X (c I) i))
    change e (j (X₀ i)) = _
    rw [hjx]
    exact restrictedEval₂_X φ X₁ hφ hx i
  apply onto e he (C := 1)
  intro i a
  refine ⟨j a * algebraMap L (Disc L r) (Z K i),?_,?_⟩
  · have hc : e (j a) = c I a := RingHom.congr_fun eq a
    rw [map_mul,hc,show e (algebraMap L (Disc L r) (Z K i)) = φ (Z K i) from hec _]
    exact (congrArg (c I a * ·) (extend_Z (baseBound K P) i)).trans (c_Z i a)
  refine (norm_mul_le _ _).trans ?_
  have hja : ‖j a‖ = ‖a‖ := norm_restrictedMap _ hb (norm_c I) a
  rw [hja,norm_algebraMap',norm_term,one_mul,Z,norm_term,norm_one,one_mul]

theorem extend_unique {D : Type} [NormedCommRing D] [IsUltrametricDist D]
    (f g : Series A I →+* D) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i : I, ∀ a, f (term i a) = g (term i a)) : f = g := by
  ext x
  exact ((hasSum_proj x).map f hf).unique
    (((hasSum_proj x).map g hg).congr_fun (fun i ↦ he i _))

theorem strict_quotient [NormedAlgebra K B]
    (h : IsCompl (valueSpace K) I) (π : Disc K r →ₐ[K] B)
    (hc : Continuous π) (hs : Function.Surjective π) :
    letI := field h.disjoint
    letI := over h.disjoint B
    IsAffinoidAlgebra (Series K I) (Series B I) := by
  let := field h.disjoint
  let := over h.disjoint (Disc K r)
  let := over h.disjoint B
  let u : Disc K r →L[K] B := ⟨π.toLinearMap,hc⟩
  have hb : Bdd π.toRingHom := ⟨‖u‖,norm_nonneg _,u.le_opNorm⟩
  have eq : (extend I hb).comp (extend I (baseBound K (Disc K r))) =
      extend I (baseBound K B) := by
    refine extend_unique _ _ ?_ (extend_cont _ _) ?_
    · exact (extend_cont I hb).comp (extend_cont I (baseBound K (Disc K r)))
    intro i a
    rw [RingHom.comp_apply,extend_term,extend_term,extend_term]
    exact congrArg (term i) (π.commutes a)
  let f : Series (Disc K r) I →ₐ[Series K I] Series B I :=
    { extend I hb with commutes' := RingHom.congr_fun eq }
  exact (strict_disc r h).of_surjective f (lift_onto π hc hs I hb)

end ScottishThirtyTwo.Laurent
end
