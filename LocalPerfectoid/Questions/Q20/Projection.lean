module
public import LocalPerfectoid.Questions.Q20.Carries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # From coefficientwise projections to the radical via explicit carries -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open TauCeti.Perfectoid Finset Filter
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R] {p n m : ℕ}
    {x y : R} {K : Type*} [NormedField K] {N : ℕ → ℕ}

theorem IntegralBound.cancel (h : IntegralBound S p (n + 1) ((p : R) * x)) (hp : IsUnit (p : R)) :
    IntegralBound S p n x := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, hz, hp.mul_left_cancel (by rw [he, pow_succ', mul_assoc])⟩

theorem IntegralBound.scale (h : IntegralBound S p n x) :
    IntegralBound S p (n + 1) ((p : R) * x) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, hz, by rw [pow_succ', mul_assoc]⟩

variable [Fact p.Prime] [IsLocalization.Away (p : S) R] [IsIntegralPerfectoid p S]
  (D : Kummer.Data p S) (Z : Roots p K)
  {d k : ℕ} {u v : R} {x₀ z₀ : S}

local notation "φ" => algebraMap S R

/-- A fixed p clears each projected coefficient. The Cauchy condition is
coefficientwise and uniform in z. A second projection on the d-fold
products is unnecessary. -/
theorem radical_of_arrays (x z : S) (A : ℕ → K → R) (hN : Monotone N)
    (hu : IsIntegral S u) (hv : IsIntegral S v) (he : (1 + u * φ (x ^ p + p * z)) * v = 1)
    (hs : ∀ j y, y ∉ H K p (N j) → A j y = 0)
    (ha : ∀ j y, IsIntegral S (A j y))
    (hclose : ∀ j, ∃ c : R, IsIntegral S c ∧
      (∑ y ∈ H K p (N j), A j y) - (p : R) * φ x = (p : R) * (φ (D.t k) ^ 2 * c))
    (hc : ∀ n, ∃ i, ∀ j ≥ i, ∀ l ≥ i, ∀ y, IntegralBound S p n (A j y - A l y))
    (hf : ∀ n, ∀ᶠ j in atTop, IntegralBound S p n
      (tuples (H K p (N j)) (ι := Fin d) (Z.weight v) (A j))) :
    ∃ h : S, x ^ p + p * z ∣ h ^ (p ^ (k + 1) * (d + 2) + d) ∧ (p : S) ∣ (h - x) ^ (p ^ k) := by
  choose f hfc using hc
  choose g hgf using (fun n ↦ eventually_atTop.1 (hf n))
  let i (n : ℕ) := f (n + 3) + g n
  let L : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (i 0) (fun n m ↦ m + i (n + 1))
  have hl (n : ℕ) : i n ≤ L n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact Nat.le_add_left _ _
  have hm (n : ℕ) : L n ≤ L (n + 1) := Nat.le_add_right _ _
  have hd (n : ℕ) (y : K) : IntegralBound S p (n + 3) (A (L (n + 1)) y - A (L n) y) := by
    have hh : f (n + 3) ≤ L n := (Nat.le_add_right _ _).trans (hl n)
    exact hfc _ _ (hh.trans (hm n)) _ hh y
  let T (n : ℕ) := H K p (N (L n))
  have hT (n : ℕ) : T n ⊆ T (n + 1) := H_mono (hN (hm n))
  have hp : IsUnit (p : R) := by
    rw [← map_natCast φ]
    exact IsLocalization.Away.algebraMap_isUnit _
  let w : (Fin d → K) → R := Z.quotient u v
  have hw (t : Fin d → K) : IsIntegral S (w t) := Z.quotient_integral u v hu hv t
  let B (n : ℕ) := tuples (T n) w (A (L n))
  choose a ha' using fun n : ℕ ↦ hp.dvd (a := ∑ y ∈ T n, A (L n) y)
  refine D.integral_limit (e := d + 1) x z a (fun n ↦ (p : R) * B n) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨c, hc', h'⟩ := hclose (L 0)
    exact ⟨c, hc', hp.mul_left_cancel (by rw [mul_sub, ← ha']; exact h')⟩
  · exact ⟨B 0, tuples_integral _ _ (ha _) hw, rfl⟩
  · intro n
    apply IntegralBound.cancel _ hp
    rw [mul_sub, ← ha', ← ha']
    have hh : (∑ y ∈ T n, A (L n) y) = ∑ y ∈ T (n + 1), A (L n) y :=
      sum_subset (hT n) (fun y _ hy ↦ hs _ _ hy)
    rw [hh, ← sum_sub_distrib]
    exact IntegralBound.sum _ _ (fun y _ ↦ hd n y)
  · intro n
    rw [← mul_sub]
    change IntegralBound S p (n + 2) _
    apply IntegralBound.scale
    unfold B
    rw [tuples_extend (hT n) w (hs (L n))]
    exact (tuples_sub _ _ (ha _) (ha _) hw (hd n)).down (by omega)
  · intro n
    have hh := hgf n (L n) ((Nat.le_add_left _ _).trans (hl n))
    change IntegralBound S p (n + 1) _
    convert hh.scale using 1
    rw [← Z.folded_power u v he d (T n) (A (L n)), ha', mul_pow, pow_succ']
    unfold B w
    ring

end ScottishTwenty.Fourier
end
