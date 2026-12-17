module
public import LocalPerfectoid.Questions.Q25.TwentyFive
public import TauCeti.RingTheory.Polynomial.Gauss.Norm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic

/-! # The isometric polynomial tower for Problem 21 -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open Polynomial ScottishTwentyFive
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem nonarch : IsNonarchimedean (NormedField.toAbsoluteValue K) :=
  IsUltrametricDist.isNonarchimedean_norm

/-- The radius-one Gauss absolute value. -/
def gauss : AbsoluteValue K[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue (nonarch (K := K)) one_pos
  IsAbsoluteValue.toAbsoluteValue (gaussNorm (NormedField.toAbsoluteValue K) 1)

theorem gauss_ultra : IsNonarchimedean (gauss (K := K)) :=
  isNonarchimedean_gaussNorm _ nonarch zero_le_one

@[simp] theorem gauss_X : gauss (X : K[X]) = 1 := by
  change gaussNorm (NormedField.toAbsoluteValue K) 1 X = 1
  simp

@[simp] theorem gauss_C (c : K) : gauss (C c) = ‖c‖ :=
  gaussNorm_C (NormedField.toAbsoluteValue K) 1 c

theorem coeff_le_gauss (f : K[X]) (n : ℕ) : ‖f.coeff n‖ ≤ gauss f := by
  simpa only [one_pow, mul_one] using! le_gaussNorm (NormedField.toAbsoluteValue K) f zero_le_one n

theorem gauss_comp_X_pow {p : ℕ} (hp : 0 < p) (f : K[X]) :
    gauss (f.comp (X ^ p)) = gauss f := by
  refine le_antisymm (gaussNorm_comp_le nonarch zero_le_one f
    (show gauss (X ^ p : K[X]) ≤ 1 by simp)) ?_
  obtain ⟨n, hn⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1 f
  have he : gauss f = ‖f.coeff n‖ := by simpa only [one_pow, mul_one] using! hn
  rw [he, ← expand_eq_comp_X_pow]
  simpa only [coeff_expand_mul hp] using coeff_le_gauss (expand K p f) (n * p)

private theorem diff_pow {a b : K[X]} (ha : gauss a ≤ 1) (hb : gauss b ≤ 1) (n : ℕ) :
    gauss (a ^ n - b ^ n) ≤ gauss (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    refine (gauss_ultra _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (gauss.nonneg _) ha).trans ih
    · rw [map_mul, map_pow]
      exact mul_le_of_le_one_left (gauss.nonneg _) (pow_le_one₀ (gauss.nonneg _) hb)

theorem gauss_diff_comp {a b : K[X]} (ha : gauss a ≤ 1) (hb : gauss b ≤ 1) (f : K[X]) :
    gauss (f.comp a - f.comp b) ≤ gauss f * gauss (a - b) := by
  rw [comp_eq_sum_left, comp_eq_sum_left, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_sub_distrib]
  obtain ⟨n, -, h⟩ := gauss_ultra.finset_image_add
    (fun n ↦ C (f.coeff n) * a ^ n - C (f.coeff n) * b ^ n) f.support
    (fun g ↦ by rw [map_zero]; exact gauss.nonneg g)
  refine h.trans ?_
  rw [← mul_sub, map_mul, gauss_C]
  exact mul_le_mul (coeff_le_gauss f n) (diff_pow ha hb n) (gauss.nonneg _) (gauss.nonneg _)

/-- The polynomial defining a single transition. -/
def transition (p : ℕ) (c : K) : K[X] := X ^ p - C c * X

theorem gauss_transition {p : ℕ} (hp : 0 < p) {c : K} (hc : ‖c‖ < 1) (f : K[X]) :
    gauss (f.comp (transition p c)) = gauss f := by
  have ht : gauss (transition p c) ≤ 1 := by
    rw [transition, sub_eq_add_neg]
    exact (gauss_ultra _ _).trans (max_le (by simp) (by simpa using hc.le))
  refine le_antisymm (gaussNorm_comp_le nonarch zero_le_one f ht) ?_
  by_cases hz : f = 0
  · simp [hz]
  have h := gauss_diff_comp (a := X ^ p) (by simp) ht f
  have he : gauss ((X : K[X]) ^ p - transition p c) = ‖c‖ := by
    rw [transition, sub_sub_cancel]
    simp
  rw [he] at h
  have hlt := h.trans_lt (mul_lt_of_lt_one_right (gauss.pos hz) hc)
  have hu := gauss_ultra (f.comp (X ^ p) - f.comp (transition p c)) (f.comp (transition p c))
  rw [sub_add_cancel, gauss_comp_X_pow hp] at hu
  exact (le_max_iff.mp hu).resolve_left hlt.not_ge

variable (p : ℕ) (c : K)

abbrev endomorphism : K[X] →+* K[X] := substMap (transition p c)

/-- The uncompleted algebraic colimit. -/
def B₀ := Tower (endomorphism p c)

instance : CommRing (B₀ p c) := inferInstanceAs (CommRing (Tower (endomorphism p c)))

/-- The map on polynomials at level i. -/
def level (i : ℕ) : K[X] →+* B₀ p c :=
  DirectLimit.Ring.of _ (step (endomorphism p c)) i

omit [IsUltrametricDist K] in
theorem repr (x : B₀ p c) : ∃ n g, x = level p c n g :=
  DirectLimit.exists_eq_mk (step (endomorphism p c)) x

omit [IsUltrametricDist K] in
theorem repr₂ (x y : B₀ p c) : ∃ n g h, x = level p c n g ∧ y = level p c n h :=
  DirectLimit.exists_eq_mk₂ (step (endomorphism p c)) x y

omit [IsUltrametricDist K] in
theorem adjacent (i : ℕ) (g : K[X]) : level p c (i + 1) (g.comp (transition p c)) =
    level p c i g := by
  have h : step (endomorphism p c) i (i + 1) (Nat.le_succ i) = endomorphism p c := by
    simp [step]
  have he : level p c (i + 1) (step (endomorphism p c) i (i + 1) (Nat.le_succ i) g) =
      level p c i g := DirectLimit.Ring.of_f (G := fun _ : ℕ ↦ K[X]) (f := step (endomorphism p c))
      (Nat.le_succ i) g
  rw [h] at he
  exact he

instance : Algebra K (B₀ p c) := ((level p c 0).comp C).toAlgebra

omit [IsUltrametricDist K] in
theorem level_const (i : ℕ) (a : K) :
    level p c i (C a) = algebraMap K (B₀ p c) a := by
  induction i with
  | zero => rfl
  | succ i ih => exact Eq.trans (by rw [C_comp]) ((adjacent p c i (C a)).trans ih)

def z (i : ℕ) : B₀ p c := level p c i X

omit [IsUltrametricDist K] in
theorem step_eq (i : ℕ) : z p c (i + 1) ^ p - algebraMap K (B₀ p c) c * z p c (i + 1) =
    z p c i := by
  have h := adjacent p c i X
  rw [X_comp, transition, map_sub, map_pow, map_mul, level_const] at h
  exact h

omit [IsUltrametricDist K] in
theorem level_eq (i : ℕ) (g : K[X]) : level p c i g = aeval (z p c i) g := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, map_add, hg, hh]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, level_const, map_mul, map_pow,
      aeval_C, aeval_X]
    rfl

variable [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

def size : B₀ p c → ℝ :=
  DirectLimit.lift (step (endomorphism p c)) (fun _ ↦ gauss) (by
    intro i j _ g
    unfold step
    generalize j - i = n
    induction n with
    | zero => rfl
    | succ n h =>
      rw [pow_succ']
      exact h.trans (gauss_transition hp.out.pos hc.out _).symm)

theorem size_level (i : ℕ) (g : K[X]) : size p c (level p c i g) = gauss g := rfl

def absValue : AbsoluteValue (B₀ p c) ℝ where
  toFun := size p c
  map_mul' x y := by
    obtain ⟨i, g, h, rfl, rfl⟩ := repr₂ p c x y
    rw [← map_mul, size_level, size_level, size_level, map_mul]
  nonneg' x := by
    obtain ⟨i, g, rfl⟩ := repr p c x
    exact gauss.nonneg g
  eq_zero' x := by
    constructor
    · obtain ⟨i, g, rfl⟩ := repr p c x
      rw [size_level, AbsoluteValue.eq_zero]
      intro h
      rw [h, map_zero]
    · rintro rfl
      rw [← map_zero (level p c 0), size_level, map_zero]
  add_le' x y := by
    obtain ⟨i, g, h, rfl, rfl⟩ := repr₂ p c x y
    rw [← map_add, size_level, size_level, size_level]
    exact gauss.add_le g h

instance : NormedCommRing (B₀ p c) :=
  { (absValue p c).toNormedRing with mul_comm := mul_comm }

@[simp] theorem norm_level (i : ℕ) (g : K[X]) : ‖level p c i g‖ = gauss g := rfl

instance : NormMulClass (B₀ p c) := ⟨fun x y ↦ map_mul (absValue p c) x y⟩

instance : IsUltrametricDist (B₀ p c) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  obtain ⟨i, g, h, rfl, rfl⟩ := repr₂ p c x y
  rw [← map_add, norm_level, norm_level, norm_level]
  exact gauss_ultra _ _

theorem norm_const (a : K) : ‖algebraMap K (B₀ p c) a‖ = ‖a‖ := by
  rw [← level_const p c 0, norm_level, gauss_C]

instance : NormOneClass (B₀ p c) := ⟨by simpa using norm_const p c 1⟩

instance : NormedAlgebra K (B₀ p c) where
  norm_smul_le a x := by rw [Algebra.smul_def, norm_mul, norm_const]

@[simp] theorem norm_z (n : ℕ) : ‖z p c n‖ = 1 := by rw [z, norm_level, gauss_X]

omit [IsUltrametricDist K] hc hp in
theorem z_generates :
    Subring.closure (Set.range (algebraMap K (B₀ p c)) ∪ Set.range (z p c)) = ⊤ := by
  let U := Subring.closure (Set.range (algebraMap K (B₀ p c)) ∪ Set.range (z p c))
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨n, g, rfl⟩ := repr p c x
  change level p c n g ∈ U
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add]; exact U.add_mem hg hh
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, level_const]
    exact U.mul_mem (Subring.subset_closure (Or.inl (Set.mem_range_self a)))
      (U.pow_mem (Subring.subset_closure (Or.inr ⟨n, rfl⟩)) m)

theorem dense_z :
    Dense (Subring.closure (Set.range (algebraMap K (B₀ p c)) ∪ Set.range (z p c)) : Set
    (B₀ p c)) := by
  rw [z_generates]
  exact dense_univ

/-- The origin is fixed by every substitution. -/
def augmentation : B₀ p c →+* K :=
  DirectLimit.Ring.lift _ (step (endomorphism p c)) K (fun _ ↦ evalRingHom 0) (by
    intro i j _ g
    unfold step
    generalize j - i = n
    induction n with
    | zero => rfl
    | succ n h =>
      rw [pow_succ']
      change eval 0 (((endomorphism p c ^ n) g).comp (transition p c)) = eval 0 g
      rw [eval_comp]
      simpa [transition, zero_pow hp.out.ne_zero] using h)

omit [IsUltrametricDist K] hc in
theorem augmentation_level (i : ℕ) (g : K[X]) :
    augmentation p c (level p c i g) = g.eval 0 := rfl

omit [IsUltrametricDist K] hc in
@[simp] theorem augmentation_z (i : ℕ) : augmentation p c (z p c i) = 0 := by
  rw [z, augmentation_level, eval_X]

theorem augmentation_norm (a : B₀ p c) : ‖augmentation p c a‖ ≤ ‖a‖ := by
  obtain ⟨i, g, rfl⟩ := repr p c a
  rw [augmentation_level, norm_level, ← coeff_zero_eq_eval_zero]
  exact coeff_le_gauss _ _

theorem augmentation_continuous : Continuous (augmentation p c) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact augmentation_norm p c _).continuous

end ScottishTwentyOne.Gauss
