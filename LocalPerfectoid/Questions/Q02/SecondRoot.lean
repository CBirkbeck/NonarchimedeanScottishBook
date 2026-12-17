module

public import LocalPerfectoid.Questions.Q02.DeepChange

/-!
# Testing two successive roots on the actual equaliser

If integral Frobenius were surjective, every integral global element
would admit two successive approximate roots. On the second chart we
can compare each one with its explicit local counterpart.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open IsUltrametricDist

variable {p : ℕ} {B C D : Type*} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [IsUltrametricDist B] [IsUltrametricDist C] [NormOneClass C]

private theorem root_sum (hp : p.Prime) (hs : ‖(p : C)‖ < 1)
    (hpow : ∀ c : C, ‖c ^ p‖ = ‖c‖ ^ p) {x y z : C}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖x ^ p + y ^ p - z ^ p‖ < 1) : ‖x + y - z‖ < 1 := by
  apply root_close hp hs hpow ((norm_add_le_max _ _).trans (max_le hx hy)) hz
  apply triangle_lt _ h
  exact (binomial hp hx hy).trans_lt
    ((mul_le_of_le_one_right (by positivity) hy).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hs))

theorem second_root_obstruction (hp : p.Prime) (hs : ‖(p : C)‖ < 1)
    (hpow : ∀ c : C, ‖c ^ p‖ = ‖c‖ ^ p)
    (f : B →+* D) (g : C →+* D)
    {r : ℝ}
    (liftSmall : ∀ x : D, ‖x‖ < r → ∃ y : B × C, boundary f g y = x ∧ ‖y‖ < 1)
    (w : B) (W t : C) (hw : ‖w‖ ≤ 1) (hW : ‖W‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (he : ‖f w - g ((W ^ p) ^ p + (t ^ p) ^ p)‖ < r)
    {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F]
    (P : D →+ F) (hb : ∀ b, P (f b) = 0)
    (hc : ∀ c, ‖P (g c)‖ ≤ ‖P (g t)‖ * ‖c‖)
    (hsmall : ‖P (g W)‖ < ‖P (g t)‖) :
    ∃ a : B × C, a ∈ equaliser f g ∧ ‖a‖ ≤ 1 ∧
      ∀ y : B × C, y ∈ equaliser f g → ‖y‖ ≤ 1 → ¬ ‖a.2 - y.2 ^ p‖ < 1 := by
  let := ultra_prod (B := B) (C := C)
  by_contra! H
  have hroot := H
  let x : B × C := (w, (W ^ p) ^ p + (t ^ p) ^ p)
  have hpw {a : C} (h : ‖a‖ ≤ 1) : ‖a ^ p‖ ≤ 1 :=
    (hpow _).trans_le (pow_le_one₀ (norm_nonneg _) h)
  have hx : ‖x‖ ≤ 1 := max_le hw
    ((norm_add_le_max _ _).trans (max_le (hpw (hpw hW)) (hpw (hpw ht))))
  obtain ⟨b, hb', hbn⟩ := liftSmall (boundary f g x) he
  have ha : x - b ∈ equaliser f g := by
    apply mem_equaliser.mpr
    apply sub_eq_zero.mp
    change boundary f g (x - b) = 0
    rw [map_sub, hb', sub_self]
  have hn : ‖x - b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hbn.le))
  obtain ⟨u, hu, hun, he₁⟩ := hroot _ ha hn
  obtain ⟨y, hy, hyn, he₂⟩ := hroot _ hu hun
  have h1 : ‖W ^ p + t ^ p - u.2‖ < 1 := by
    apply root_sum hp hs hpow (hpw hW) (hpw ht) ((norm_snd_le u).trans hun)
    apply triangle_lt _ he₁
    change ‖x.2 - (x.2 - b.2)‖ < 1
    rw [sub_sub_cancel]
    exact (norm_snd_le b).trans_lt hbn
  have h2 := root_sum hp hs hpow hW ht ((norm_snd_le y).trans hyn) (triangle_lt h1 he₂)
  have hpos := (norm_nonneg _).trans_lt hsmall
  have h3 := (hc (W + t - y.2)).trans_lt (mul_lt_of_lt_one_right hpos h2)
  rw [map_sub, map_add, map_sub, map_add, ← mem_equaliser.mp hy, hb, sub_zero] at h3
  rw [norm_add_eq_max_of_norm_ne_norm hsmall.ne, max_eq_right hsmall.le] at h3
  exact (lt_irrefl _ h3)

end ScottishBook.Question02.Carry
end
end
