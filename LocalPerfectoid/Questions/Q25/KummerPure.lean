module
public import LocalPerfectoid.Questions.Q25.KummerDetect

/-! # Pure and off-diagonal parts of rational functions at a Gauss valuation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial
open scoped Pointwise

variable {σ C F : Type} [NontriviallyNormedField C]
    [NontriviallyNormedField F] {p : ℕ}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ

structure Gauss (φ : T →+* F) : Prop where
  coeff_le : ∀ (f : T) (d : N), ‖f.coeff d‖ ≤ ‖φ f‖
  exists_coeff : ∀ (f : T), ∃ d, ‖f.coeff d‖ = ‖φ f‖
  approx : ∀ (x : F) (ε : ℝ), 0 < ε → ∃ d n : T, ‖φ d‖ = 1 ∧ ‖φ d * x - φ n‖ ≤ ε

def Pure (p : ℕ) (f : T) := ∀ d ∈ f.support, ∃ u : N, d = p • u
def Off (p : ℕ) (f : T) := ∀ d : N, f.coeff (p • d) = 0

theorem pure_zero : Pure p (0 : T) := by simp [Pure]

theorem pure_one : Pure p (1 : T) := by
  intro d hd
  rw [support_one, mem_singleton] at hd
  exact ⟨0, by rw [hd, smul_zero]⟩

theorem pure_monomial (d : N) (a : C) : Pure p (monomial (p • d) a) :=
  fun _ h ↦ ⟨d, mem_singleton.mp (support_monomial_subset h)⟩

theorem Pure.add {f g : T} (hf : Pure p f) (hg : Pure p g) : Pure p (f + g) := by
  classical
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (hf d) (hg d)

theorem Pure.neg {f : T} (hf : Pure p f) : Pure p (-f) := by
  unfold Pure
  rwa [support_neg]

theorem Pure.mul {f g : T} (hf : Pure p f) (hg : Pure p g) : Pure p (f * g) := by
  classical
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (support_mul _ _ hd)
  obtain ⟨x, rfl⟩ := hf u hu
  obtain ⟨y, rfl⟩ := hg v hv
  exact ⟨x + y, (smul_add _ _ _).symm⟩

theorem off_zero : Off p (0 : T) := by simp [Off]

theorem Off.neg {f : T} (h : Off p f) : Off p (-f) := by
  intro d
  simp [h d]

theorem Off.add {f g : T} (hf : Off p f) (hg : Off p g) : Off p (f + g) := by
  intro d
  simp [hf d, hg d]

theorem Off.mul {f g : T} (hf : Pure p f) (hg : Off p g) : Off p (f * g) := by
  classical
  intro d
  by_contra h
  obtain ⟨u, hu, v, hv, he⟩ := mem_add.mp (support_mul f g (mem_support_iff.mpr h))
  obtain ⟨x, rfl⟩ := hf u hu
  have hv' : v = p • (d - x) := by
    ext i
    have hi := DFunLike.congr_fun he i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
    simp only [Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub_left_distrib]
    omega
  exact mem_support_iff.mp hv (by rw [hv', hg])

variable (φ : MvPolynomial σ C →+* F) (p)

/-- Rational functions in the p-th powers of the variables. -/
def pureField : Subfield F where
  carrier := {x | ∃ d n : T, Pure p d ∧ Pure p n ∧ φ d ≠ 0 ∧ φ d * x = φ n}
  one_mem' := ⟨1, 1, pure_one, pure_one, by simp, by simp⟩
  zero_mem' := ⟨1, 0, pure_one, pure_zero, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨d, a, hd, ha, hd₀, hx⟩ ⟨e, b, he, hb, he₀, hy⟩
    refine ⟨d * e, e * a + d * b, hd.mul he, (he.mul ha).add (hd.mul hb),
      by rw [map_mul]; exact mul_ne_zero hd₀ he₀, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨d, a, hd, ha, hd₀, hx⟩
    exact ⟨d, -a, hd, ha.neg, hd₀, by rw [map_neg, mul_neg, hx]⟩
  mul_mem' := by
    rintro x y ⟨d, a, hd, ha, hd₀, hx⟩ ⟨e, b, he, hb, he₀, hy⟩
    refine ⟨d * e, a * b, hd.mul he, ha.mul hb,
      by rw [map_mul]; exact mul_ne_zero hd₀ he₀, ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring
  inv_mem' := by
    rintro x ⟨d, a, hd, ha, hd₀, hx⟩
    by_cases h : x = 0
    · exact ⟨1, 0, pure_one, pure_zero, by simp, by simp [h]⟩
    exact ⟨a, d, ha, hd, by rw [← hx]; exact mul_ne_zero hd₀ h,
      by rw [← hx, mul_inv_cancel_right₀ h]⟩

def mixed : AddSubgroup F where
  carrier := {x | ∃ d n : T, Pure p d ∧ Off p n ∧ φ d ≠ 0 ∧ φ d * x = φ n}
  zero_mem' := ⟨1, 0, pure_one, off_zero, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨d, a, hd, ha, hd₀, hx⟩ ⟨e, b, he, hb, he₀, hy⟩
    refine ⟨d * e, e * a + d * b, hd.mul he, (Off.mul he ha).add (Off.mul hd hb),
      by rw [map_mul]; exact mul_ne_zero hd₀ he₀, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨d, a, hd, ha, hd₀, hx⟩
    exact ⟨d, -a, hd, ha.neg, hd₀, by rw [map_neg, mul_neg, hx]⟩

variable {φ p}

theorem Pure.mem {f : T} (hf : Pure p f) : φ f ∈ pureField p φ :=
  ⟨1, f, pure_one, hf, by simp, by simp⟩

theorem Off.mem {f : T} (hf : Off p f) : φ f ∈ mixed p φ :=
  ⟨1, f, pure_one, hf, by simp, by simp⟩

theorem mixed_mul {x y : F} (hx : x ∈ pureField p φ) (hy : y ∈ mixed p φ) :
    x * y ∈ mixed p φ := by
  obtain ⟨d, a, hd, ha, hd₀, hx⟩ := hx
  obtain ⟨e, b, he, hb, he₀, hy⟩ := hy
  refine ⟨d * e, a * b, hd.mul he, Off.mul ha hb,
    by rw [map_mul]; exact mul_ne_zero hd₀ he₀, ?_⟩
  rw [map_mul, map_mul, ← hx, ← hy]
  ring

theorem Gauss.sep_poly (G : Gauss φ) {f g : T} (hf : Pure p f) (hg : Off p g) :
    ‖φ f‖ ≤ ‖φ f + φ g‖ := by
  obtain ⟨d, hd⟩ := G.exists_coeff f
  rw [← hd, ← map_add]
  by_cases h : f.coeff d = 0
  · rw [h, norm_zero]; exact norm_nonneg _
  obtain ⟨x, rfl⟩ := hf d (mem_support_iff.mpr h)
  simpa [hg x] using G.coeff_le (f + g) (p • x)

theorem Gauss.sep (G : Gauss φ) {x y : F} (hx : x ∈ pureField p φ)
    (hy : y ∈ mixed p φ) : ‖x‖ ≤ ‖x + y‖ := by
  obtain ⟨d, a, hd, ha, hd₀, hx⟩ := hx
  obtain ⟨e, b, he, hb, he₀, hy⟩ := hy
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (mul_ne_zero hd₀ he₀))
  rw [← norm_mul, ← norm_mul, mul_add, mul_assoc, mul_assoc, hy]
  rw [← mul_assoc, mul_comm (φ d), mul_assoc, hx]
  simpa only [map_mul] using G.sep_poly (he.mul ha) (Off.mul hd hb)

end ScottishTwentyFive.Eventual.Stable.Kummer
end
