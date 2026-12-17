module

public import LocalPerfectoid.Questions.Q02.BoundedLift
import Mathlib.Tactic.Linarith

/-!
# Detecting a missing global root without tilting the affinoid

Work with the actual equaliser of the two restrictions. In the signed
construction the pair (w, W + t^p) has a small discrepancy where
t^p restricts to p²z. Remove this discrepancy using the bounded lift.
A global root would have to be close on the annulus to W₁ + t.
An overlap coefficient vanishing on the disc rules this out.

The functional only needs an upper bound on the annulus, attained on t.
Its value on W₁ is small because W₁ and w₁ agree modulo p.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open IsUltrametricDist

variable {p : ℕ} {B C D : Type*} [NormedCommRing B] [NormedCommRing C]
  [NormedCommRing D]

def boundary (f : B →+* D) (g : C →+* D) : B × C →+ D where
  toFun x := f x.1 - g x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

def equaliser (f : B →+* D) (g : C →+* D) : Subring (B × C) :=
  RingHom.eqLocus (f.comp (RingHom.fst B C)) (g.comp (RingHom.snd B C))

theorem mem_equaliser {f : B →+* D} {g : C →+* D} {x : B × C} :
    x ∈ equaliser f g ↔ f x.1 = g x.2 := Iff.rfl

variable [IsUltrametricDist B] [IsUltrametricDist C]

theorem ultra_prod : IsUltrametricDist (B × C) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  exact max_le ((norm_add_le_max x.1 y.1).trans
    (max_le_max (norm_fst_le x) (norm_fst_le y)))
    ((norm_add_le_max x.2 y.2).trans (max_le_max (norm_snd_le x) (norm_snd_le y)))

theorem triangle_lt {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y z : E} {r : ℝ} (h : ‖x - y‖ < r) (h' : ‖y - z‖ < r) : ‖x - z‖ < r := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max _ _).trans_lt (max_lt h h')

variable [NormOneClass C]

private theorem sum_error (hp : p.Prime) (hs : ‖(p : C)‖ < 1)
    {x y : C} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ < 1 := by
  exact (binomial hp hx hy).trans_lt
    ((mul_le_of_le_one_right (by positivity) hy).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hs))

/-- Detect closeness of roots in the residue ring of a power-multiplicative
annulus. No multiplicativity on products of different elements is needed. -/
theorem root_close (hp : p.Prime) (hs : ‖(p : C)‖ < 1)
    (hpow : ∀ c : C, ‖c ^ p‖ = ‖c‖ ^ p) {x y : C}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x ^ p - y ^ p‖ < 1) : ‖x - y‖ < 1 := by
  have hd : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have he := sum_error hp hs hd hy
  rw [sub_add_cancel, show x ^ p - ((x - y) ^ p + y ^ p) = (x ^ p - y ^ p) - (x - y) ^ p by ring,
    norm_sub_rev] at he
  have H := triangle_lt (z := (0 : C)) he (by rwa [sub_zero])
  rw [sub_zero, hpow] at H
  exact lt_of_not_ge fun hh ↦ H.not_ge (one_le_pow₀ hh)

/-- Obstruction on the actual fibre product. Here P extracts the coefficient
of u^(-1/p) v^(3/p) with zero torus exponents. -/
theorem no_root [NormOneClass B] (hp : p.Prime) (hs : ‖(p : C)‖ < 1)
    (hpow : ∀ c : C, ‖c ^ p‖ = ‖c‖ ^ p)
    (f : B →+* D) (g : C →+* D)
    {r : ℝ}
    (liftSmall : ∀ x : D, ‖x‖ < r → ∃ y : B × C, boundary f g y = x ∧ ‖y‖ < 1)
    (w : B) (W t : C) (hw : ‖w‖ ≤ 1) (hW : ‖W‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (he : ‖f (w ^ p) - g (W ^ p + t ^ p)‖ < r)
    {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F]
    (P : D →+ F) (hb : ∀ b, P (f b) = 0)
    (hc : ∀ c, ‖P (g c)‖ ≤ ‖P (g t)‖ * ‖c‖)
    (hsmall : ‖P (g W)‖ < ‖P (g t)‖) :
    ∃ a : B × C, a ∈ equaliser f g ∧ ‖a‖ ≤ 1 ∧
      ∀ y : B × C, y ∈ equaliser f g → ‖y‖ ≤ 1 → ¬ ‖a.2 - y.2 ^ p‖ < 1 := by
  let := ultra_prod (B := B) (C := C)
  let x : B × C := (w ^ p, W ^ p + t ^ p)
  have hx : ‖x‖ ≤ 1 :=
    max_le ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hw))
      ((norm_add_le_max _ _).trans
        (max_le ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hW))
          ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ht))))
  obtain ⟨b, hb', hbn⟩ := liftSmall (boundary f g x) he
  refine ⟨x - b, ?_, ?_, ?_⟩
  · apply mem_equaliser.mpr
    apply sub_eq_zero.mp
    change boundary f g (x - b) = 0
    rw [map_sub, hb', sub_self]
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hbn.le))
  intro y hy hyn h
  have h1 : ‖(W + t) ^ p - y.2 ^ p‖ < 1 := by
    apply triangle_lt (sum_error hp hs hW ht)
    apply triangle_lt _ h
    change ‖x.2 - (x.2 - b.2)‖ < 1
    rw [sub_sub_cancel]
    exact (norm_snd_le b).trans_lt hbn
  have h2 := root_close hp hs hpow ((norm_add_le_max _ _).trans (max_le hW ht))
    ((norm_snd_le y).trans hyn) h1
  have hpos := (norm_nonneg _).trans_lt hsmall
  have h3 := (hc (W + t - y.2)).trans_lt (mul_lt_of_lt_one_right hpos h2)
  rw [map_sub, map_add, map_sub, map_add, ← mem_equaliser.mp hy, hb, sub_zero] at h3
  rw [norm_add_eq_max_of_norm_ne_norm hsmall.ne, max_eq_right hsmall.le] at h3
  exact (lt_irrefl _ h3)

end ScottishBook.Question02.Carry
end
