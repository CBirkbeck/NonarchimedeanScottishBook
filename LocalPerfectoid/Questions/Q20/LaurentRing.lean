module
public import LocalPerfectoid.Shared.PerfectoidStable
public import LocalPerfectoid.Questions.Q09.LaurentCover
import Mathlib.Tactic.Ring

/-! # Integral Laurent polynomials in a tower of compatible roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open LocalPerfectoid.ScottishBook.Step Polynomial Filter
variable {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (x : ℕ → S)
  {p : ℕ} (hx : ∀ n, x (n + 1) ^ p = x n) (hu : ∀ n, IsUnit (x n))

def polys : Subring S where
  carrier := {z | ∀ᶠ n in atTop, ∃ (m : ℕ) (e : R[X]), e.eval₂ j (x n) = (x n) ^ m * z}
  one_mem' := Eventually.of_forall fun _ ↦ ⟨0, 1, by simp⟩
  zero_mem' := Eventually.of_forall fun _ ↦ ⟨0, 0, by simp⟩
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with n hn
    obtain ⟨m, e, he⟩ := hn
    exact ⟨m, -e, by rw [eval₂_neg, he, mul_neg]⟩
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n hn hm
    obtain ⟨k, e, he⟩ := hn
    obtain ⟨l, f, hf⟩ := hm
    exact ⟨k + l, X ^ l * e + X ^ k * f, by
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_X, he, hf, pow_add]; ring⟩
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n hn hm
    obtain ⟨k, e, he⟩ := hn
    obtain ⟨l, f, hf⟩ := hm
    exact ⟨k + l, e * f, by rw [eval₂_mul, he, hf, pow_add]; ring⟩

theorem coeff (a : R) : j a ∈ polys j x :=
  Eventually.of_forall fun _ ↦ ⟨0, C a, by simp⟩

include hx in
theorem pos (n : ℕ) : x n ∈ polys j x := by
  filter_upwards [later j x hx (x n) ⟨n, X, eval₂_X _ _⟩] with m hm
  obtain ⟨e, he⟩ := hm
  exact ⟨0, e, by simpa using he⟩

include hx in
theorem neg (n : ℕ) {a : S} (ha : x n * a = 1) : a ∈ polys j x := by
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, 1, by simp [ha]⟩
  | succ m _ ih =>
    obtain ⟨k, e, he⟩ := ih
    exact ⟨p * k, e.comp (X ^ p), by rw [eval₂_comp, eval₂_pow, eval₂_X, pow_mul, hx, he]⟩

local notation "D" => polys j x

def incl : R →+* D := j.codRestrict (polys j x) (coeff j x)

include hx hu in
theorem units (n : ℕ) : ∃ u : (polys j x)ˣ, (↑u : D).val = x n := by
  obtain ⟨a, ha⟩ := (hu n).exists_right_inv
  exact ⟨⟨⟨_, pos j x hx n⟩, ⟨_, neg j x hx n ha⟩,
    Subtype.ext ha, Subtype.ext ((mul_comm _ _).trans ha)⟩, rfl⟩

end ScottishTwenty.Laurent
end
