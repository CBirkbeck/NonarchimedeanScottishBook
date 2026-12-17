module
public import LocalPerfectoid.Questions.Q20.DeepLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Passage from folded arrays to the sharp principal relation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Finset Filter
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R] {p n m : ℕ}
    {x y : R} {K : Type*} [NormedField K] {N : ℕ → ℕ}

variable [Fact p.Prime] [IsLocalization.Away (p : S) R] [IsIntegralPerfectoid p S]
  (D : Kummer.Data p S) (Z : Roots p K)
  {d k : ℕ} {u v : R} {x₀ z₀ : S}

local notation "φ" => algebraMap S R

theorem power_of_arrays (r : ℕ) (hd₀ : 0 < d) (x f : S) (A : ℕ → K → R) (hN : Monotone N)
    (hu : IsIntegral S u) (hv : IsIntegral S v) (he : (1 + u * φ f) * v = 1)
    (hs : ∀ j y, y ∉ H K p (N j) → A j y = 0)
    (ha : ∀ j y, IsIntegral S (A j y))
    (hclose : ∀ j, ∃ c : R, IsIntegral S c ∧
      (∑ y ∈ H K p (N j), A j y) - φ x = φ (D.t k) * c)
    (hc : ∀ n, ∃ i, ∀ j ≥ i, ∀ l ≥ i, ∀ y, IntegralBound S p n (A j y - A l y))
    (hf : ∀ n, ∀ᶠ j in atTop, IntegralBound S p n
      (tuples (H K p (N j)) (ι := Fin d) (Z.weight v) (A j))) :
    ∃ h : S, f ∣ h ^ d ∧ (p : S) ∣ (h - D.t r ^ 2 * x) ^ (p ^ k) := by
  choose f₀ hfc using hc
  choose g hgf using (fun n ↦ eventually_atTop.1 (hf n))
  let i (n : ℕ) := f₀ (n + 2) + g (n + 1)
  let L : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (i 0) (fun n m ↦ m + i (n + 1))
  have hl (n : ℕ) : i n ≤ L n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact Nat.le_add_left _ _
  have hm (n : ℕ) : L n ≤ L (n + 1) := Nat.le_add_right _ _
  have hd (n : ℕ) (y : K) : IntegralBound S p (n + 2) (A (L (n + 1)) y - A (L n) y) := by
    have hh : f₀ (n + 2) ≤ L n := (Nat.le_add_right _ _).trans (hl n)
    exact hfc _ _ (hh.trans (hm n)) _ hh y
  let T (n : ℕ) := H K p (N (L n))
  have hT (n : ℕ) : T n ⊆ T (n + 1) := H_mono (hN (hm n))
  let w : (Fin d → K) → R := Z.quotient u v
  have hw (t : Fin d → K) : IsIntegral S (w t) := Z.quotient_integral u v hu hv t
  let B (n : ℕ) := tuples (T n) w (A (L n))
  refine power_limit D r hd₀ x f (fun n ↦ ∑ y ∈ T n, A (L n) y) B (hclose _)
    (tuples_integral _ _ (ha _) hw) ?_ ?_ ?_
  · intro n
    have hh : (∑ y ∈ T n, A (L n) y) = ∑ y ∈ T (n + 1), A (L n) y :=
      sum_subset (hT n) (fun y _ hy ↦ hs _ _ hy)
    rw [hh, ← sum_sub_distrib]
    exact IntegralBound.sum _ _ (fun y _ ↦ hd n y)
  · intro n
    unfold B
    rw [tuples_extend (hT n) w (hs (L n))]
    exact tuples_sub _ _ (ha _) (ha _) hw (hd n)
  · intro n
    have hh := hgf (n + 1) (L n) ((Nat.le_add_left _ _).trans (hl n))
    rw [← Z.folded_power u v he d (T n) (A (L n))] at hh
    exact hh

end ScottishTwenty.Fourier.Deep
end
