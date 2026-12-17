module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The two-endpoint Laurent norm
Expand in both π and T, so the residue field need not carry a norm. The
completion is taken only after imposing both endpoint bounds. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace AddMonoidAlgebra Finset IsUltrametricDist
open scoped Pointwise Classical

abbrev Exp := ℤ × ℤ

def wt (s : ℝ) (i : Exp) := Real.exp (-(i.1 : ℝ) + s * i.2)
def W (l r : ℝ) (i : Exp) := max (wt l i) (wt r i)

theorem positive (l r : ℝ) (i : Exp) : 0 < W l r i :=
  lt_of_lt_of_le (Real.exp_pos _) (le_max_left ..)

theorem wt_add (s : ℝ) (i j : Exp) : wt s (i + j) = wt s i * wt s j := by
  simp only [wt, Prod.fst_add, Prod.snd_add, Int.cast_add, ← Real.exp_add]
  congr 1
  ring

theorem W_add (l r : ℝ) (i j : Exp) : W l r (i + j) ≤ W l r i * W l r j := by
  rw [W, wt_add, wt_add]
  exact max_le (mul_le_mul (le_max_left ..) (le_max_left ..) (Real.exp_pos _).le
    (positive ..).le) (mul_le_mul (le_max_right ..) (le_max_right ..)
      (Real.exp_pos _).le (positive ..).le)

theorem wt_le {l r s : ℝ} (hl : l ≤ s) (hr : s ≤ r) (i : Exp) : wt s i ≤ W l r i := by
  rcases le_total (i.2 : ℝ) 0 with hi | hi
  · exact le_max_of_le_left (Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonpos_right hl hi) _))
  exact le_max_of_le_right (Real.exp_le_exp.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_right hr hi) _))

def Poly (k : Type) [Field k] (_l _r : ℝ) := AddMonoidAlgebra k Exp
variable {k : Type} [Field k] {l r s : ℝ}
instance : CommRing (Poly k l r) := inferInstanceAs (CommRing (AddMonoidAlgebra k Exp))
def cf (x : Poly k l r) := (x : AddMonoidAlgebra k Exp).coeff
def mono (i : Exp) (a : k) : Poly k l r := single i a

theorem cf_mono (i j : Exp) (a : k) :
    cf (mono i a : Poly k l r) j = if i = j then a else 0 := by
  simp [mono, cf, Finsupp.single_apply]
theorem mono_mul (i j : Exp) (a b : k) :
    (mono i a : Poly k l r) * mono j b = mono (i + j) (a * b) := single_mul_single ..

def size (x : Poly k l r) :=
  (insert 0 (cf x).support).sup' (insert_nonempty _ _)
    fun i ↦ if cf x i = 0 then (0 : ℝ) else W l r i

theorem attains (x : Poly k l r) :
    size x = 0 ∨ ∃ i, cf x i ≠ 0 ∧ size x = W l r i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' (insert_nonempty (0 : Exp) (cf x).support)
    fun i ↦ if cf x i = 0 then (0 : ℝ) else W l r i
  unfold size
  rw [h]
  split
  · exact Or.inl rfl
  next hi => exact Or.inr ⟨i, hi, rfl⟩

theorem nonneg (x : Poly k l r) : 0 ≤ size x := by
  rcases attains x with h | ⟨i, _, h⟩
  · exact h.ge
  exact (positive l r i).le.trans_eq h.symm

theorem term_le (x : Poly k l r) (i : Exp) (hi : cf x i ≠ 0) : W l r i ≤ size x := by
  simpa only [size, ite_eq_right hi] using le_sup'
    (fun j ↦ if cf x j = 0 then (0 : ℝ) else W l r j)
    (mem_insert_of_mem (Finsupp.mem_support_iff.mpr hi) : i ∈ insert 0 (cf x).support)

theorem size_le {x : Poly k l r} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, cf x i ≠ 0 → W l r i ≤ c) : size x ≤ c := by
  rcases attains x with e | ⟨i, hi, e⟩
  · exact e.trans_le hc
  exact e.trans_le (h i hi)

theorem size_add (x y : Poly k l r) : size (x + y) ≤ max (size x) (size y) := by
  apply size_le ((nonneg x).trans (le_max_left ..))
  intro i hi
  change cf x i + cf y i ≠ 0 at hi
  by_cases h : cf x i = 0
  · rw [h, zero_add] at hi
    exact le_max_of_le_right (term_le y i hi)
  exact le_max_of_le_left (term_le x i h)

theorem size_mul (x y : Poly k l r) : size (x * y) ≤ size x * size y := by
  apply size_le (mul_nonneg (nonneg x) (nonneg y))
  intro i hi
  obtain ⟨j, hj, t, ht, rfl⟩ := Finset.mem_add.mp
    (support_coeff_mul_subset (x : AddMonoidAlgebra k Exp) y (Finsupp.mem_support_iff.mpr hi))
  exact (W_add ..).trans (mul_le_mul (term_le x j (Finsupp.mem_support_iff.mp hj))
    (term_le y t (Finsupp.mem_support_iff.mp ht)) (positive ..).le (nonneg _))

def ringNorm : RingNorm (Poly k l r) where
  toFun := size
  map_zero' := le_antisymm (size_le le_rfl fun _ h ↦ False.elim (h rfl)) (nonneg _)
  eq_zero_of_map_eq_zero' x h := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    by_contra hi
    exact (positive l r i).not_ge ((term_le x i hi).trans_eq h)
  mul_le' := size_mul
  add_le' x y := (size_add x y).trans (max_le (le_add_of_nonneg_right (nonneg y))
    (le_add_of_nonneg_left (nonneg x)))
  neg' x := by
    have h (y : Poly k l r) : size (-y) ≤ size y := by
      apply size_le (nonneg _)
      intro i hi
      change -cf y i ≠ 0 at hi
      exact term_le y i (neg_ne_zero.mp hi)
    exact (h x).antisymm (by simpa using h (-x))

instance : NormedCommRing (Poly k l r) :=
  { (ringNorm (k := k) (l := l) (r := r)).toNormedRing with mul_comm := mul_comm }
instance : IsUltrametricDist (Poly k l r) :=
  isUltrametricDist_of_isNonarchimedean_norm size_add

theorem norm_mono (i : Exp) {a : k} (ha : a ≠ 0) : ‖(mono i a : Poly k l r)‖ = W l r i := by
  refine le_antisymm (size_le (positive ..).le ?_) (term_le _ i (by simp [cf_mono, ha]))
  intro j hj
  by_cases h : i = j
  · rw [h]
  simp [cf_mono, h] at hj

instance : NormOneClass (Poly k l r) where
  norm_one := by
    change ‖(mono 0 (1 : k) : Poly k l r)‖ = 1
    simp [norm_mono _ one_ne_zero, W, wt]

abbrev R (k : Type) [Field k] (l r : ℝ) := Completion (Poly k l r)
instance : IsUltrametricDist (R k l r) := by
  apply isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
  exact norm_add_le_max a b

instance : NormOneClass (R k l r) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

def term (i : Exp) (a : k) : R k l r := ↑(mono i a : Poly k l r)
theorem norm_term (i : Exp) {a : k} (ha : a ≠ 0) : ‖(term i a : R k l r)‖ = W l r i :=
  (Completion.norm_coe _).trans (norm_mono i ha)
theorem term_mul (i j : Exp) (a b : k) :
    (term i a : R k l r) * term j b = term (i + j) (a * b) := by
  unfold term
  rw [← Completion.coe_mul, mono_mul]
def c (l r : ℝ) : k →+* R k l r :=
  Completion.coeRingHom.comp (show k →+* Poly k l r from singleZeroRingHom)

end ScottishThirty.Annulus
end
