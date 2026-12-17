module
public import LocalPerfectoid.Questions.Q20.ShellSplitting
public import Mathlib.Algebra.CharP.Lemmas

/-! # Frobenius estimates with an ultrametric norm -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {T : Type} [NormedCommRing T] [IsUltrametricDist T]

theorem ultrametric_sub (x y : T) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using norm_add_le_max x (-y)

omit [IsUltrametricDist T] in
theorem unit_mul {x y : T} (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

private def ball (h : ‖(1 : T)‖ ≤ 1) : Subring T where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' ha hb := (unit_mul hb).trans ha
  one_mem' := h
  add_mem' ha hb := (norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

theorem frobenius_estimate {p : ℕ} (hp : p.Prime)
    (h : ‖(1 : T)‖ ≤ 1) (x y : T) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x ^ p - y ^ p - (x - y) ^ p‖ ≤ ‖(p : T)‖ := by
  let V := ball h
  let a : V := ⟨x, hx⟩
  let b : V := ⟨y, hy⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a - b) b
  rw [sub_add_cancel] at hr
  have he := congrArg V.subtype hr
  simp only [map_pow, map_mul, map_sub, map_add, map_natCast, Subring.subtype_apply] at he
  change x ^ p = (x - y) ^ p + y ^ p + (p : T) * (x - y) * y * r.val at he
  rw [he, add_right_comm, add_sub_cancel_right, add_sub_cancel_left]
  have hs : ‖x - y‖ ≤ 1 := (ultrametric_sub _ _).trans (max_le hx hy)
  exact (unit_mul (show ‖r.val‖ ≤ 1 from r.property)).trans ((unit_mul hy).trans (unit_mul hs))

variable {p : ℕ} (hp : p.Prime) (h : ‖(1 : T)‖ ≤ 1)
    (hpm : ∀ x : T, ‖x ^ p‖ = ‖x‖ ^ p)
include hp hpm

theorem approx_integral {x y : T} (hx : ‖x‖ ≤ 1) (hy : ‖y ^ p - x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  by_contra! h
  have h1 := one_lt_pow₀ h hp.ne_zero
  rw [← hpm] at h1
  exact h1.not_ge (by simpa only [sub_add_cancel] using
    (norm_add_le_max (y ^ p - x) x).trans (max_le hy hx))

include h

theorem close_roots {r : ℝ} (hr : 0 ≤ r) (hp' : ‖(p : T)‖ ≤ r ^ p)
    (x y : T) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : ‖x ^ p - y ^ p‖ ≤ r ^ p) :
    ‖x - y‖ ≤ r := by
  have hu := frobenius_estimate hp h x y hx hy
  have hh := (ultrametric_sub _ _).trans (max_le he (hu.trans hp'))
  rw [sub_sub_cancel, hpm] at hh
  exact le_of_pow_le_pow_left₀ hp.ne_zero hr hh

theorem correct_root {r : ℝ} (hr' : r ≤ 1) (hp' : ‖(p : T)‖ ≤ r ^ p)
    (x y u : T) (hy : ‖y‖ ≤ 1) (hu : ‖u‖ ≤ r) (he : ‖y ^ p - x‖ ≤ r ^ p) :
    ‖y - u‖ ≤ 1 ∧ ‖(y - u) ^ p - x‖ ≤ r ^ p := by
  refine ⟨(ultrametric_sub _ _).trans (max_le hy (hu.trans hr')), ?_⟩
  have hs := frobenius_estimate hp h y u hy (hu.trans hr')
  have hh : ‖u ^ p‖ ≤ r ^ p := by rw [hpm]; exact pow_le_pow_left₀ (norm_nonneg _) hu _
  have h' := (ultrametric_sub _ _).trans (max_le he hh)
  rw [sub_right_comm] at h'
  have hd := (ultrametric_sub _ _).trans (max_le h' (hs.trans hp'))
  rwa [sub_sub_sub_cancel_left] at hd

end ScottishTwenty.Shell
end
