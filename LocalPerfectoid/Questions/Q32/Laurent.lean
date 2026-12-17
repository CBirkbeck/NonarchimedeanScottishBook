module
public import LocalPerfectoid.Questions.Q32.WeightedDescent
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Weighted Laurent polynomials with real exponents -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open AddMonoidAlgebra Finset IsUltrametricDist

variable (A : Type) [NormedCommRing A] (I : Submodule ℚ ℝ)

/-- Finite Laurent sums, with the choice of norm fixed by the subgroup. -/
def Poly := AddMonoidAlgebra A I
instance : CommRing (Poly A I) := inferInstanceAs (CommRing (AddMonoidAlgebra A I))

variable {A I}
def cf (x : Poly A I) := (x : AddMonoidAlgebra A I).coeff
def mono (i : I) (a : A) : Poly A I := single i a

theorem cf_mono (i j : I) (a : A) : cf (mono i a) j = if i = j then a else 0 := by
  simp [cf, mono, Finsupp.single_apply]
theorem cf_add (x y : Poly A I) (i : I) : cf (x + y) i = cf x i + cf y i := by
  rfl
theorem cf_neg (x : Poly A I) (i : I) : cf (-x) i = -cf x i := by
  rfl
theorem cf_zero (i : I) : cf (0 : Poly A I) i = 0 := rfl
theorem mono_mul (i j : I) (a b : A) : mono i a * mono j b = mono (i + j) (a * b) :=
  single_mul_single i j a b
theorem mono_add (i : I) (a b : A) : mono i (a + b) = mono i a + mono i b :=
  single_add i a b
theorem mono_zero (i : I) : mono i (0 : A) = 0 := single_zero _

def size (x : Poly A I) :=
  (insert 0 (cf x).support).sup' (insert_nonempty _ _) fun i ↦ ‖cf x i‖ * Real.exp i.val
theorem attains (x : Poly A I) : ∃ i : I, size x = ‖cf x i‖ * Real.exp i.val := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' (insert_nonempty (0 : I) (cf x).support)
    fun i ↦ ‖cf x i‖ * Real.exp i.val
  exact ⟨i, h⟩
theorem nonneg (x : Poly A I) : 0 ≤ size x := by
  obtain ⟨i, h⟩ := attains x
  rw [h]
  positivity
theorem term_le (x : Poly A I) (i : I) : ‖cf x i‖ * Real.exp i.val ≤ size x := by
  by_cases h : cf x i = 0
  · simpa [h] using nonneg x
  exact le_sup' (fun i ↦ ‖cf x i‖ * Real.exp i.val)
    (mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))
theorem size_mono (i : I) (a : A) : size (mono i a) = ‖a‖ * Real.exp i.val := by
  refine le_antisymm ?_ (by simpa [cf_mono] using term_le (mono i a) i)
  obtain ⟨j, h⟩ := attains (mono i a)
  rw [h, cf_mono]
  split
  · subst j; exact le_rfl
  simp only [norm_zero, zero_mul]
  positivity

variable [IsUltrametricDist A]
theorem size_add (x y : Poly A I) : size (x + y) ≤ max (size x) (size y) := by
  obtain ⟨i, h⟩ := attains (x + y)
  rw [h, cf_add]
  refine (mul_le_mul_of_nonneg_right (norm_add_le_max _ _) (Real.exp_pos _).le).trans ?_
  rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max (term_le x i) (term_le y i)

theorem size_mul (x y : Poly A I) : size (x * y) ≤ size x * size y := by
  obtain ⟨i, h⟩ := attains (x * y)
  rw [h, ← le_div_iff₀ (Real.exp_pos _)]
  have hh := div_nonneg (mul_nonneg (nonneg x) (nonneg y)) (Real.exp_pos i.val).le
  have eq := coeff_mul (R := A) (M := ↥I) x y i
  change cf (x * y) i = _ at eq
  rw [eq, Finsupp.sum]
  apply norm_sum_le_of_forall_le_of_nonneg hh
  intro j _
  rw [Finsupp.sum]
  apply norm_sum_le_of_forall_le_of_nonneg hh
  intro k _
  split
  next he =>
    subst i
    rw [le_div_iff₀ (Real.exp_pos _), Submodule.coe_add, Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity : 0 ≤
      Real.exp j.val * Real.exp k.val)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul (term_le x j) (term_le y k) (by positivity) (nonneg x)
  simpa using hh

def ringNorm : RingNorm (Poly A I) where
  toFun := size
  map_zero' := by obtain ⟨i, h⟩ := attains (0 : Poly A I); simpa [cf_zero] using h
  eq_zero_of_map_eq_zero' x h := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    have hi := term_le x i
    rw [h] at hi
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_left hi (Real.exp_pos _)).antisymm (norm_nonneg _))
  mul_le' := size_mul
  add_le' x y := (size_add x y).trans (max_le (le_add_of_nonneg_right (nonneg y))
    (le_add_of_nonneg_left (nonneg x)))
  neg' x := by
    have h (y : Poly A I) : size (-y) ≤ size y := by
      obtain ⟨i, hi⟩ := attains (-y)
      rw [hi, cf_neg, norm_neg]
      exact term_le y i
    exact (h x).antisymm (by simpa using h (-x))

instance : NormedCommRing (Poly A I) :=
  { (ringNorm (A := A) (I := I)).toNormedRing with mul_comm := mul_comm }
instance : IsUltrametricDist (Poly A I) :=
  isUltrametricDist_of_isNonarchimedean_norm size_add
theorem norm_mono (i : I) (a : A) : ‖mono i a‖ = ‖a‖ * Real.exp i.val := size_mono i a
instance [NormOneClass A] : NormOneClass (Poly A I) where
  norm_one := by change ‖mono (0 : I) (1 : A)‖ = 1; simpa using norm_mono (0 : I) (1 : A)

end ScottishThirtyTwo.Laurent
end
