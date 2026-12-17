module
public import LocalPerfectoid.Questions.Q32.Overfield
/-! # Functoriality for bounded homomorphisms and the perfectoid extension -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology
open TauCeti TauCeti.Huber TauCeti.Perfectoid
variable {A B K : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B] {I : Submodule ℚ ℝ}
    [NontriviallyNormedField K] [IsUltrametricDist K]

def polyMap (I : Submodule ℚ ℝ) (f : A →+* B) : Poly A I →+* Poly B I :=
  AddMonoidAlgebra.mapRingHom I f

def Bdd (f : A →+* B) := ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖f a‖ ≤ C * ‖a‖
variable {f : A →+* B}

theorem polyMap_cont (I : Submodule ℚ ℝ) (hf : Bdd f) : Continuous (polyMap I f) := by
  obtain ⟨C, hC, h⟩ := hf
  apply AddMonoidHomClass.continuous_of_bound _ C
  intro x
  obtain ⟨i, hi⟩ := attains (polyMap I f x)
  have hc : cf (polyMap I f x) i = f (cf x i) := rfl
  change size _ ≤ C * size _
  rw [hi, hc]
  refine (mul_le_mul_of_nonneg_right (h _) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (term_le x i) hC

def extend (I : Submodule ℚ ℝ) (hf : Bdd f) : Series A I →+* Series B I :=
  Completion.extensionHom (Completion.coeRingHom.comp (polyMap I f))
    (Completion.continuous_coeRingHom.comp (polyMap_cont I hf))

@[fun_prop] theorem extend_cont (I : Submodule ℚ ℝ) (hf : Bdd f) :
    Continuous (extend I hf) := Completion.continuous_extension

theorem extend_term (hf : Bdd f) (i : I) (a : A) :
    extend I hf (term i a) = term i (f a) := by
  rw [extend, term, Completion.extensionHom_coe]
  exact congrArg (Completion.coeRingHom : Poly B I →+* Series B I)
    (show polyMap I f (mono i a) = mono i
      (f a) from AddMonoidAlgebra.map_single f.toAddMonoidHom a i)

theorem extend_c (I : Submodule ℚ ℝ) (hf : Bdd f) (a : A) :
    extend I hf (c I a) = c I (f a) := extend_term hf 0 a

theorem extend_Z (hf : Bdd f) (i : I) : extend I hf (Z A i) = Z B i := by
  rw [Z, extend_term, map_one]; rfl

@[fun_prop] theorem c_cont (I : Submodule ℚ ℝ) : Continuous (c (A := A) I) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (by simp [norm_c])

theorem split (I : Submodule ℚ ℝ) [CompleteSpace A] :
    LocalPerfectoid.ScottishBook.LinearlySplit (c (A := A) I) := by
  have hc : Continuous (coeff (A := A) (0 : I)) := AddMonoidHom.continuous_extension _ _
  refine ⟨c_cont I, coeff 0, hc, ?_, ?_⟩
  · change coeff (0 : I) (↑(mono (0 : I) (1 : A)) : Series A I) = 1
    rw [coeff_coe, cf_mono, ite_eq_left rfl]
  intro a b
  have hb := hasSum_proj b
  have h := (hb.mul_left (c I a)).map (coeff (0 : I)) hc
  have h' := (hb.map (coeff (0 : I)) hc).mul_left a
  refine h.unique (h'.congr_fun (fun i ↦ ?_))
  symm
  change a * coeff (0 : I) (term i (coeff i b)) =
    coeff (0 : I) (term 0 a * term i (coeff i b))
  rw [term_mul, zero_add, term, term, coeff_coe, coeff_coe, cf_mono, cf_mono]
  split <;> simp

abbrev alg {F : Type} [NormedField F] (g : F →+* A) (hg : ∀ a, ‖g a‖ ≤ ‖a‖) :
    NormedAlgebra F A :=
  letI := g.toAlgebra
  { norm_smul_le := fun a x ↦ (norm_mul_le (g a) x).trans
      (mul_le_mul_of_nonneg_right (hg a) (norm_nonneg x)) }

theorem baseBound (K A : Type) [NontriviallyNormedField K] [NormedCommRing A]
    [NormedAlgebra K A] : Bdd (algebraMap K A) :=
  ⟨‖(1 : A)‖, norm_nonneg _, fun a ↦ by rw [norm_algebraMap, mul_comm]⟩

private theorem sum_le {J : Type} {x : A} {f : J → A} (h : HasSum f x)
    {C : ℝ} (hc : 0 ≤ C) (hl : ∀ i, ‖f i‖ ≤ C) : ‖x‖ ≤ C :=
  le_of_tendsto h.norm (Eventually.of_forall fun _ ↦
    norm_sum_le_of_forall_le_of_nonneg hc (fun i _ ↦ hl i))

variable [CompleteSpace K] [CompleteSpace A]
theorem action_bound [NormedAlgebra K A] (x : Series K I) (y : Series A I) :
    ‖extend I (baseBound K A) x * y‖ ≤ ‖x‖ * ‖y‖ := by
  apply sum_le (((hasSum_proj x).map _ (extend_cont I (baseBound K A))).mul_right y)
    (by positivity)
  intro i
  apply sum_le ((hasSum_proj y).mul_left _) (by positivity)
  intro j
  refine le_trans ?_ (mul_le_mul (proj_bound i x) (proj_bound j y) (norm_nonneg _) (norm_nonneg _))
  change ‖extend I (baseBound K A) (term i (coeff i x)) * term j (coeff j y)‖ ≤
    ‖term i (coeff i x)‖ * ‖term j (coeff j y)‖
  rw [extend_term, term_mul, norm_term, norm_term, norm_term, Submodule.coe_add, Real.exp_add,
    ← Algebra.smul_def, norm_smul, mul_mul_mul_comm]

abbrev over (h : Disjoint (valueSpace K) I) (A : Type) [NormedCommRing A]
    [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra K A] :
    letI := field h
    NormedAlgebra (Series K I) (Series A I) :=
  letI := field h
  letI := (extend I (baseBound K A)).toAlgebra
  { norm_smul_le := action_bound }

variable [NormOneClass A] [IsTateRing A]
theorem perfect (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K A] (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A] (ha : IsPowMul (‖·‖ : A → ℝ)) (I : Submodule ℚ ℝ) :
    letI := alg ((c I).comp (algebraMap K A)) (by intro x; simp [norm_c, norm_algebraMap'])
    letI := IsTateRing.of_normedAlgebra K (Series A I)
    IsPerfectoidTateRing p (Series A I) := by
  let := alg ((c I).comp (algebraMap K A)) (by intro x; simp [norm_c, norm_algebraMap'])
  let := IsTateRing.of_normedAlgebra K (Series A I)
  let g : A →ₐ[K] Series A I := { c I with commutes' := fun _ ↦ rfl }
  have hh (i : I) (n : ℕ) (_ : 0 < n) : ‖Z A i ^ n‖ = ‖Z A i‖ ^ n := by
    rw [← (expansion (A := A) I).nsmul]
    simp [Z, norm_term, nsmul_eq_mul, Real.exp_natCast_mul]
  obtain ⟨hpow, hex⟩ := (expansion (A := A) I).norm_and_expansion ha hh
  refine Weighted.perfectoid_of_expansions g (Z A) ?_ hpow (fun a ↦ (norm_c I a).le) hex
  intro i
  obtain ⟨j, rfl⟩ := divisible p hp.out.pos i
  exact ⟨_, (expansion (A := A) I).nsmul _ _⟩

end ScottishThirtyTwo.Laurent
end
