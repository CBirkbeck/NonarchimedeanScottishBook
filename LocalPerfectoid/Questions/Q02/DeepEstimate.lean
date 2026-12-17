module

public import LocalPerfectoid.Questions.Q02.Twist

/-!
# The carry estimate at every prime

Put ρ = |p|, α = ρ^(1/p), δ = ρ^(1/p²). Taking a₁ of size ρα
makes its square strictly smaller than the linear term even for p = 2.
To see the obstruction we will extract *two* successive roots.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open Filter Topology IsUltrametricDist LocalPerfectoid.Mixed

structure Radii (p : ℕ) (ρ α δ : ℝ) : Prop where
  prime : p.Prime
  pos : 0 < ρ
  small : ρ < 1
  apos : 0 ≤ α
  asm : α < 1
  dpos : 0 ≤ δ
  dsm : δ < 1
  ap : α ^ p = ρ
  dp : δ ^ p = α

variable {p : ℕ} {ρ α δ : ℝ}

namespace Radii
variable (H : Radii p ρ α δ)
include H

theorem ra : ρ ≤ α := H.ap ▸ pow_le_of_le_one H.apos H.asm.le H.prime.ne_zero

theorem ad : α ≤ δ := H.dp ▸ pow_le_of_le_one H.dpos H.dsm.le H.prime.ne_zero

theorem rd : ρ ≤ α * δ := by
  calc
    ρ = α ^ p := H.ap.symm
    _ ≤ α ^ 2 := pow_le_pow_of_le_one H.apos H.asm.le H.prime.two_le
    _ ≤ α * δ := by rw [sq]; exact mul_le_mul_of_nonneg_left H.ad H.apos

theorem gap {t : ℝ} (ht : 0 ≤ t) (he : (t ^ p) ^ p = ρ ^ 2 * α) : α * δ < t := by
  have ha := H.pos.trans_le H.ra
  have hb : ρ * α < 1 := (mul_le_of_le_one_right H.pos.le H.asm.le).trans_lt H.small
  by_contra! h
  have h' := pow_le_pow_left₀ ht h p
  rw [mul_pow, H.ap, H.dp] at h'
  have h'' := pow_le_pow_left₀ (pow_nonneg ht _) h' p
  rw [he] at h''
  apply (h''.trans (pow_le_pow_of_le_one (mul_nonneg H.pos.le H.apos)
    hb.le H.prime.two_le)).not_gt
  rw [mul_pow, sq α]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ha H.asm) (pow_pos H.pos _)

end Radii

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  [NormMulClass R] [CompleteSpace R]

omit [NormOneClass R] [CompleteSpace R] [IsUltrametricDist R] in
private theorem sign_error (hp : p.Prime) (y : R) :
    ‖(1 + (-y) ^ p) - (1 - y ^ p)‖ ≤ ‖(p : R)‖ * ‖y ^ p‖ := by
  by_cases h : p = 2
  · subst p
    rw [show (1 + (-y) ^ 2) - (1 - y ^ 2) = (↑(2 : ℕ) : R) * y ^ 2 by norm_num; ring, norm_mul]
  rw [(hp.odd_of_ne_two h).neg_pow, ← sub_eq_add_neg, sub_self, norm_zero]
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem deep_tower (H : Radii p ‖(p : R)‖ α δ) {a : ℕ → R}
    (ha : ∀ n, ‖a n‖ ≤ 1) (hpow : ∀ n, a (n + 1) ^ p = a n)
    (ha₁ : ‖a 1‖ ≤ ‖(p : R)‖ * α) (ha₂ : ‖a 2‖ ≤ α * δ) :
    ∃ q : ℕ → R, (∀ n, Tendsto (approx p (fun _ ↦ 1) a n) atTop (𝓝 (q n))) ∧
      ‖q 0 - (1 - (p : R) * a 1)‖ ≤ ‖(p : R)‖ ^ 2 * α * δ := by
  obtain ⟨q, hlim, hq, -, herr, -⟩ := corrected_difference H.prime H.small
    (x := fun _ ↦ 1) (y := a) (fun _ ↦ norm_one.le) ha (fun _ ↦ one_pow _) hpow
  refine ⟨q, hlim, ?_⟩
  have hρ := H.pos.le
  have hα := H.apos
  have hδ := H.dpos
  have hfirst : ‖q 1 - (1 - a 1)‖ ≤ ‖(p : R)‖ * α * δ := by
    rw [mul_assoc]
    apply triangle (y := approx p (fun _ ↦ (1 : R)) a 1 1)
    · apply (herr 1 1).trans
      rw [show 1 + 1 = 2 by rfl, sq]
      exact mul_le_mul_of_nonneg_left H.rd hρ
    apply triangle (y := 1 + (-a 2) ^ p)
    · have h := binomial H.prime (x := (1 : R)) (y := -a 2) norm_one.le
        (by rw [norm_neg]; exact ha _)
      rw [one_pow, norm_one, mul_one, norm_neg] at h
      simpa [approx, sub_eq_add_neg] using h.trans (mul_le_mul_of_nonneg_left ha₂ hρ)
    have h := sign_error H.prime (a 2)
    rw [show a 2 ^ p = a 1 from hpow 1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ha₁.trans
      ((mul_le_of_le_one_right hρ H.asm.le).trans H.rd)) hρ)
  let x := q 1 - 1
  have hx' : ‖x - (-a 1)‖ ≤ ‖(p : R)‖ * α * δ := by
    rwa [show x - (-a 1) = q 1 - (1 - a 1) by dsimp [x]; ring]
  have hx : ‖x‖ ≤ ‖(p : R)‖ * α := by
    have h := triangle (z := (0 : R))
      (hx'.trans (mul_le_of_le_one_right (mul_nonneg hρ hα) H.dsm.le))
      (by rw [sub_zero, norm_neg]; exact ha₁)
    rwa [sub_zero] at h
  have hx1 := hx.trans ((mul_le_of_le_one_right hρ H.asm.le).trans H.small.le)
  rw [← hq 0, show q (0 + 1) = 1 + x by dsimp [x]; ring]
  apply triangle (y := 1 + (p : R) * x)
  · apply (linearisation H.prime hx1).trans
    apply max_le
    · apply (pow_le_pow_of_le_one (norm_nonneg _) hx1 H.prime.two_le).trans
      apply (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
      rw [mul_pow, sq α, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H.ad hα) (sq_nonneg _)
    · rw [sq, mul_assoc ‖(p : R)‖ ‖(p : R)‖ α]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx hρ)
        (hx.trans ((mul_le_of_le_one_right hρ H.asm.le).trans (H.ra.trans H.ad)))
        (norm_nonneg _) (by positivity)
  · rw [show 1 + (p : R) * x - (1 - (p : R) * a 1) = (p : R) * (x - (-a 1)) by ring,
      norm_mul, sq, mul_assoc ‖(p : R)‖ ‖(p : R)‖ α, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx' hρ

end ScottishBook.Question02.Carry
end
end
