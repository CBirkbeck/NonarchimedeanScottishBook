module

public import LocalPerfectoid.Questions.Q20.Unscaled
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Weighted digits of an approximate root

Choose a single sequence of roots by principal approximation, before
specifying any seminorm. Weighting the remainders by successive powers
of π gives control even on the zero locus of π.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]

/-- Each digit has an extra power divisible by the current remainder. -/
theorem root_digits [IsIntegralPerfectoid p S] (D : Data p S) (x : S) (k : ℕ)
    (π : S) (hd : π ∣ D.t 1) :
    ∃ X Z : ℕ → S, X 0 = x ∧ (∀ i, X i = Z i ^ (p ^ k) + π * X (i + 1)) ∧
      ∀ i, X i ∣ Z i ^ (p ^ k + 1) := by
  choose z hz he using fun a : S ↦ unscaled D a k
  choose d hd' using fun a ↦ hd.trans (he a)
  let X : ℕ → S := Nat.rec x (fun _ y ↦ -d y)
  refine ⟨X, fun i ↦ z (X i), rfl, fun i ↦ ?_, fun i ↦ hz _⟩
  change X i = z (X i) ^ (p ^ k) + π * -d (X i)
  rw [mul_neg, ← hd' (X i)]
  ring

/-- X and Y are the remainders and digits after multiplication by π^i
and u^i respectively. -/
theorem weighted_digits [IsIntegralPerfectoid p S] (D : Data p S) (x : S) (k : ℕ)
    (π u : S) (hd : π ∣ D.t 1) (hu : u ^ (p ^ k) = π) :
    ∃ X Y : ℕ → S, X 0 = x ∧ (∀ i, X i = Y i ^ (p ^ k) + X (i + 1)) ∧
      (∀ i, X i ∣ Y i ^ (p ^ k + 1)) ∧ ∀ i, π ^ i ∣ X i := by
  obtain ⟨a, z, ha, hz, he⟩ := root_digits D x k π hd
  have h (i : ℕ) : (u ^ i) ^ (p ^ k) = π ^ i := by rw [← pow_mul, Nat.mul_comm, pow_mul, hu]
  refine ⟨fun i ↦ π ^ i * a i, fun i ↦ u ^ i * z i, by simp [ha], fun i ↦ ?_, fun i ↦ ?_,
    fun _ ↦ dvd_mul_right _ _⟩
  · change π ^ i * a i = (u ^ i * z i) ^ (p ^ k) + π ^ (i + 1) * a (i + 1)
    rw [mul_pow, h, pow_succ π, hz i, mul_add, mul_assoc]
  rw [mul_pow, pow_succ (u ^ i), h]
  exact mul_dvd_mul (dvd_mul_right _ _) (he i)

/-- The exponent remaining after N steps. -/
def exponent (Q N : ℕ) : ℝ := ((Q : ℝ) / (Q + 1)) ^ N

variable {X Y : ℕ → S} {Q : ℕ} (v : MulRingSeminorm S)
  (hv : IsNonarchimedean v) (hb : ∀ a, v a ≤ 1)

lemma exponent_pos (hQ : 0 < Q) (N : ℕ) : 0 < exponent Q N := by
  unfold exponent
  positivity

lemma exponent_mono (Q : ℕ) : Antitone (exponent Q) := by
  intro a b hab
  apply pow_le_pow_of_le_one (by positivity) _ hab
  exact (div_le_one (by positivity)).mpr (by linarith)

include hb in
lemma semile_of_dvd {x y : S} (h : x ∣ y) : v y ≤ v x := by
  obtain ⟨z, rfl⟩ := h
  rw [map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (hb _)

include hv hb in
/-- Both the weighted remainder and the next digit obey the same
recursive bound. This also covers seminorms vanishing on x. -/
theorem weighted_bound (hQ : 0 < Q) (he : ∀ i, X i = Y i ^ Q + X (i + 1))
    (hd : ∀ i, X i ∣ Y i ^ (Q + 1)) (i : ℕ) :
    v (X i) ≤ v (X 0) ^ exponent Q i ∧
      v (Y i) ^ Q ≤ v (X 0) ^ exponent Q (i + 1) := by
  have step (j : ℕ) (hx : v (X j) ≤ v (X 0) ^ exponent Q j) :
      v (Y j) ^ Q ≤ v (X 0) ^ exponent Q (j + 1) := by
    let b : ℝ := Q / ((Q : ℝ) + 1)
    have h : v (Y j) ^ (Q + 1) ≤ v (X 0) ^ exponent Q j := by
      rw [← map_pow]
      exact (semile_of_dvd v hb (hd j)).trans hx
    have hq : ((Q + 1 : ℕ) : ℝ) * b = Q := by
      simp only [Nat.cast_add, Nat.cast_one, b]
      field_simp
    have hh := Real.rpow_le_rpow (pow_nonneg (apply_nonneg _ _) _) h
      (show 0 ≤ b by unfold b; positivity)
    rw [← Real.rpow_natCast_mul (apply_nonneg _ _), hq, Real.rpow_natCast,
      ← Real.rpow_mul (apply_nonneg _ _)] at hh
    simpa only [exponent, pow_succ, b] using hh
  suffices hx : v (X i) ≤ v (X 0) ^ exponent Q i from ⟨hx, step i hx⟩
  induction i with
  | zero => simp [exponent]
  | succ i ih =>
    have hh := Real.rpow_le_rpow_of_exponent_ge_of_imp (apply_nonneg v (X 0)) (hb _)
      (exponent_mono Q (Nat.le_succ i)) (fun _ h ↦ ((exponent_pos hQ i).ne' h).elim)
    rw [show X (i + 1) = X i + -(Y i ^ Q) by rw [he i]; abel]
    apply (hv _ _).trans
    rw [map_neg_eq_map, map_pow]
    exact max_le (ih.trans hh) (step i ih)

omit hp in
theorem weighted_radical_map {R : Type*} [CommRing R] (f : S →+* R) {x H : S}
    (h : H ∈ (Ideal.span {x}).radical) : f H ∈ (Ideal.span {f x}).radical := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, Ideal.mem_span_singleton.mpr (by
    rw [← map_pow]
    exact map_dvd f (Ideal.mem_span_singleton.mp hm))⟩

omit hp in
theorem weighted_mem (hQ : 0 < Q) (he : ∀ i, X i = Y i ^ Q + X (i + 1))
    (hd : ∀ i, X i ∣ Y i ^ (Q + 1)) (N : ℕ) :
    ∑ i ∈ Finset.range N, Y i ∈ (Ideal.span {X 0}).radical := by
  let I := (Ideal.span {X 0}).radical
  have hy (i : ℕ) (hx : X i ∈ I) : Y i ∈ I :=
    Ideal.mem_radical_of_pow_mem (I.mem_of_dvd (hd i) hx)
  apply Ideal.sum_mem
  intro i hi
  clear hi
  apply hy
  induction i with
  | zero => exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  | succ i ih =>
    rw [show X (i + 1) = X i - Y i ^ Q by rw [he i]; abel]
    exact I.sub_mem ih (I.mem_of_dvd (dvd_pow_self _ hQ.ne') (hy _ ih))

end ScottishTwenty.Fourier.Deep
end
