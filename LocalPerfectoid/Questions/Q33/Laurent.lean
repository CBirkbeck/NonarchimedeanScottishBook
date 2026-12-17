module
public import LocalPerfectoid.Questions.Q32.Overfield

/-! # The weighted Laurent extension and its constant coefficient

Use all real exponents in the Laurent construction from Problem 32.
The coefficient ring need not be complete. On passing to completions,
the projection takes values in its completion.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open ScottishThirtyTwo.Laurent UniformSpace

abbrev I : Submodule ℚ ℝ := ⊤

abbrev D (A : Type) [NormedCommRing A] := Poly A I
abbrev B (A : Type) [NormedCommRing A] [IsUltrametricDist A] := Series A I

variable {A : Type} [NormedCommRing A]

def embed : A →+* D A := AddMonoidAlgebra.singleZeroRingHom
def project : D A →+ A := extract 0

theorem expand (x : D A) : ∑ i ∈ (cf x).support, mono i (cf x i) = x :=
  AddMonoidAlgebra.sum_coeff_single (R := A) (M := ↥I) x

@[simp] theorem project_embed (a : A) : project (embed a) = a := by
  change cf (mono (0 : I) a) 0 = a
  simp [cf_mono]

theorem project_mul (a : A) (x : D A) : project (embed a * x) = a * project x := by
  rw [← expand x, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change cf (mono (0 : I) a * mono i (cf x i)) 0 = a * cf (mono i (cf x i)) 0
  rw [mono_mul, zero_add, cf_mono, cf_mono]
  split <;> simp

variable [IsUltrametricDist A]

theorem norm_project (x : D A) : ‖project x‖ ≤ ‖x‖ := by
  change ‖cf x 0‖ ≤ size x
  simpa using term_le x 0

theorem norm_embed (a : A) : ‖embed a‖ = ‖a‖ := by
  change ‖mono (0 : I) a‖ = ‖a‖
  simp [norm_mono]

/-- Constants as a subring of the completed weighted Laurent ring. -/
def c : A →+* B A := Completion.coeRingHom.comp embed

theorem norm_c (a : A) : ‖c a‖ = ‖a‖ :=
  (Completion.norm_coe _).trans (norm_embed a)

theorem cont_c : Continuous (c (A := A)) :=
  Isometry.continuous (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_c])

def intoCompletion : D A →+ Completion A :=
  Completion.coeRingHom.toAddMonoidHom.comp project

theorem cont_intoCompletion : Continuous (intoCompletion (A := A)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    change ‖(↑(project x) : Completion A)‖ ≤ 1 * ‖x‖
    rw [one_mul, Completion.norm_coe]
    exact norm_project x

/-- The continuous constant coefficient on the completed ring. -/
def projectB : B A →+ Completion A := intoCompletion.extension cont_intoCompletion

theorem cont_projectB : Continuous (projectB (A := A)) :=
  AddMonoidHom.continuous_extension _ _

theorem projectB_coe (x : D A) : projectB (↑x : B A) = (↑(project x) : Completion A) :=
  AddMonoidHom.extension_coe _ _ _

theorem norm_projectB (x : B A) : ‖projectB x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le cont_projectB.norm continuous_norm) ?_
  intro y
  rw [projectB_coe, Completion.norm_coe, Completion.norm_coe]
  exact norm_project y

@[simp] theorem projectB_c (a : A) : projectB (c a) = (↑a : Completion A) := by
  change projectB (↑(embed a) : B A) = _
  rw [projectB_coe, project_embed]

theorem projectB_mul (a : A) (x : B A) :
    projectB (c a * x) = (↑a : Completion A) * projectB x := by
  refine Completion.induction_on x (isClosed_eq (cont_projectB.comp
    (continuous_const.mul continuous_id)) (continuous_const.mul cont_projectB)) ?_
  intro y
  change projectB ((↑(embed a) : B A) * (↑y : B A)) = _
  rw [← Completion.coe_mul, projectB_coe, project_mul, projectB_coe, Completion.coe_mul]

end ScottishThirtyThree.Laurent
end
