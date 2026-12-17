module

public import LocalPerfectoid.Questions.Q30.IdealLayer
public import Mathlib.Algebra.Prime.Lemmas

/-!
# Detecting the first two powers of a prime by a truncated remainder

For a multiplicative map modulo the cube of a prime element, take
the inverse images of its first two powers. The obstruction to finite
generation passes from the first to the second. The target can be
the polynomial ring over the scalar field, even if the prime splits
after extension to the ordinary coefficient field.
-/

@[expose] public section
namespace ScottishThirty.Deformation
namespace Truncated

variable {A R : Type*} [CommRing A] [CommRing R]
  (F : A →+ R) (q : R)
  (hm : ∀ x y, q ^ 3 ∣ F (x * y) - F x * F y)

def level (k : ℕ) (hk : k ≤ 3) (hm : ∀ x y, q ^ 3 ∣ F (x * y) - F x * F y) :
    Ideal A where
  carrier := {x | q ^ k ∣ F x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change q ^ k ∣ F (x + y)
    rw [map_add]
    exact dvd_add hx hy
  smul_mem' := by
    intro a x hx
    exact (dvd_sub_left (dvd_mul_of_dvd_right (show q ^ k ∣ F x from hx) (F a))).mp
      ((pow_dvd_pow q hk).trans (hm a x))

include hm

theorem level_mul {i j : ℕ} (h : i + j ≤ 3) :
    level F q i (by omega) hm * level F q j (by omega) hm ≤ level F q (i+j) h hm := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hd : q ^ (i+j) ∣ F x * F y := by
    rw [pow_add]
    exact mul_dvd_mul hx hy
  exact (dvd_sub_left hd).mp ((pow_dvd_pow q h).trans (hm x y))

variable [IsDomain R]

theorem test (hq : Prime q) {z x : A} (hz : q ∣ F z) (hz' : ¬ q ^ 2 ∣ F z)
    (h : q ^ 3 ∣ F (z*x)) : q ^ 2 ∣ F x := by
  have he := (dvd_sub_right h).mp (hm z x)
  obtain ⟨w,hw⟩ := hz
  have hw' : ¬ q ∣ w := fun hw' ↦ hz' (by rw [hw,sq]; exact mul_dvd_mul_left q hw')
  rw [hw,mul_assoc,pow_succ' q 2] at he
  exact hq.pow_dvd_of_dvd_mul_left 2 hw' ((mul_dvd_mul_iff_left hq.ne_zero).mp he)

/-- Multiplication by any element of exact order one embeds the
first layer in the second. No separability assumption occurs here. -/
theorem fg (hq : Prime q) (hn : IsNoetherianRing (A ⧸ level F q 1 (by decide) hm))
    (hj : (level F q 2 (by decide) hm).FG) : (level F q 1 (by decide) hm).FG := by
  apply fg_layer hn hj _ (level_mul F q hm (i := 1) (j := 1) (by decide))
  · intro z hz hz' x _ hx
    apply test F q hm hq (show q ∣ F z by simpa using (show q ^ 1 ∣ F z from hz)) hz'
    exact level_mul F q hm (i := 1) (j := 2) (by decide) hx
  · exact fun _ hx ↦ (pow_dvd_pow q (by decide : 1 ≤ 2)).trans hx

end Truncated
end ScottishThirty.Deformation
