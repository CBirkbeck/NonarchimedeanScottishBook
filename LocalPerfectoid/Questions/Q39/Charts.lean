module
public import LocalPerfectoid.Questions.Q39.ProductRefinement
public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-! # Fractions on finite intersections of affine blowup charts
The product d of k denominators belongs to I^k. The ring of fractions
R[I^k/d] is taken inside R[1/d], including when d is a zero divisor. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

def den (t : Fin k → α) := ∏ i, f (t i)
abbrev ideal := Ideal.span (Set.range f)

theorem den_mem (t : Fin k → α) : den f t ∈ ideal f ^ k := by
  simpa [den] using Ideal.prod_mem_prod (s := Finset.univ)
    (I := fun _ : Fin k ↦ ideal f) (x := fun i ↦ f (t i))
    (fun i _ ↦ Ideal.subset_span ⟨t i, rfl⟩)

abbrev Loc (t : Fin k → α) := Localization.Away (den f t)
abbrev chart (t : Fin k → α) :=
  (ideal f ^ k).affineBlowup (den f t) (Loc f t)
abbrev Sections (k : ℕ) := ∀ t : Fin k → α, Loc f t
def Regular (z : Sections f k) := ∀ t, z t ∈ chart f t

/-- A common denominator for all entries. -/
def fraction (m : ℕ) (x : Cochains R α k) : Sections f k :=
  fun t ↦ (Away.invSelf (den f t)) ^ m * algebraMap R (Loc f t) (x t)

theorem spec (m : ℕ) (x : Cochains R α k) (t : Fin k → α) :
    algebraMap R (Loc f t) (den f t) ^ m * fraction f m x t = algebraMap R (Loc f t) (x t) := by
  rw [fraction, ← mul_assoc, ← mul_pow, Away.mul_invSelf, one_pow, one_mul]

theorem eq_iff (m : ℕ) (x : Cochains R α k) (z : Sections f k) :
    fraction f m x = z ↔ ∀ t, algebraMap R (Loc f t) (den f t) ^ m * z t =
      algebraMap R (Loc f t) (x t) := by
  constructor
  · rintro rfl; exact spec f m x
  intro h
  funext t
  exact (Away.algebraMap_pow_isUnit (S := Loc f t) (den f t) m).mul_left_cancel
    ((spec f m x t).trans (h t).symm)

theorem regular_fraction {x : Cochains R α k} (hx : IntegralArray (ideal f) m x) :
    Regular f (fraction f m x) := fun t ↦
  (Ideal.mem_affineBlowup_iff (den_mem f t)).mpr
    ⟨m, x t, by rw [← pow_mul]; exact hx t, spec f m x t⟩

theorem common {ι : Type*} [Finite ι] (a : ι → ℕ) : ∃ m, ∀ t, a t ≤ m := by
  let := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup a, fun t ↦ Finset.le_sup (f := a) (Finset.mem_univ t)⟩

/-- All degrees, with the exponent chosen uniformly over the finite cover. -/
theorem regular_iff [Finite α] (z : Sections f k) :
    Regular f z ↔ ∃ m x, IntegralArray (ideal f) m x ∧ fraction f m x = z := by
  constructor
  · intro hz
    choose a x hx he using fun t ↦ (Ideal.mem_affineBlowup_iff (den_mem f t)).mp (hz t)
    obtain ⟨m, hm⟩ := common a
    refine ⟨m, fun t ↦ den f t ^ (m - a t) * x t, ?_, (eq_iff ..).mpr ?_⟩
    · intro t
      have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow (den_mem f t) (m - a t)) (hx t)
      rw [← pow_add, Nat.sub_add_cancel (hm t), ← pow_mul] at hh
      exact hh
    intro t
    rw [map_mul, map_pow, ← he t, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm t)]
  rintro ⟨m, x, hx, rfl⟩
  exact regular_fraction f hx

/-- Increase the common exponent by n. -/
def raiseBy (n k : ℕ) := pull (@id α) (fun i ↦ f i ^ n) k

theorem raise_apply (n : ℕ) (x : Cochains R α k) (t : Fin k → α) :
    raiseBy f n k x t = den f t ^ n * x t := by
  simp only [raiseBy, pull_apply, Finset.prod_pow, den, Function.id_comp]

theorem raise_integral {x : Cochains R α k} (hx : IntegralArray (ideal f) m x) (n : ℕ) :
    IntegralArray (ideal f) (m + n) (raiseBy f n k x) := by
  intro t
  rw [raise_apply, Nat.mul_add, add_comm, pow_add, pow_mul]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (den_mem f t) n) (hx t)

theorem raise_terms {x : Cochains R α k} (hx : x ∈ terms f m k) (n : ℕ) :
    raiseBy f n k x ∈ terms f (m + n) k :=
  ⟨hx.1.pullback _ _, raise_integral f hx.2 n⟩

theorem raise_diff (m n : ℕ) (x : Cochains R α k) :
    differential (fun a ↦ f a ^ (m + n)) _ (raiseBy f n _ x) =
      raiseBy f n _ (differential (fun a ↦ f a ^ m) _ x) :=
  differential_pull id (fun a ↦ f a ^ n) (fun a ↦ f a ^ m)
    (fun a ↦ f a ^ (m + n)) (fun _ ↦ pow_add _ m n) x

theorem raise_fraction (m n : ℕ) (x : Cochains R α k) :
    fraction f (m + n) (raiseBy f n _ x) = fraction f m x := by
  refine (eq_iff ..).mpr (fun t ↦ ?_)
  rw [raise_apply, map_mul, map_pow, ← spec f m x t, add_comm m n, pow_add, mul_assoc]

/-- Equality in a localization is eventual equality of the numerators.
Cancellation of the denominator in R would give a false statement. -/
theorem equal_iff [Finite α] (m : ℕ) (x y : Cochains R α k) :
    fraction f m x = fraction f m y ↔ ∃ n, raiseBy f n k x = raiseBy f n k y := by
  constructor
  · intro he
    have h (t : Fin k → α) : ∃ n, den f t ^ n * x t = den f t ^ n * y t := by
      apply Away.exists_of_eq (S := Loc f t)
      rw [← spec f m x t, ← spec f m y t, he]
    choose d hd using h
    obtain ⟨n, hn⟩ := common d
    refine ⟨n, ?_⟩
    funext t
    rw [raise_apply, raise_apply]
    have h' := congrArg (den f t ^ (n - d t) * ·) (hd t)
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn t)] using h'
  rintro ⟨n, hn⟩
  rw [← raise_fraction f m n x, hn, raise_fraction]

end ScottishThirtyNine.Charts
end
