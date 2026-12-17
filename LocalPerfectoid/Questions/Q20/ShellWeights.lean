module
public import LocalPerfectoid.Questions.Q20.RelativeApproximation
import Mathlib.Analysis.Normed.Ring.Units

/-! # Constructing the weights for a family of Laurent shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Perfectoid IsUltrametricDist

section Unit
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    [CompleteSpace R] (hn : IsPowMul (‖·‖ : R → ℝ))

include hn in
private theorem inverse_near {r : ℝ} (hr : 0 < r) (x y z : R)
    (hx : x * z = 1) (hz : ‖z‖ ≤ r⁻¹) (hy : ‖x - y‖ < r) :
    ∃ b : R, y * b = 1 ∧ ‖b‖ ≤ r⁻¹ := by
  let e := (x - y) * z
  have he : ‖e‖ < 1 :=
    (norm_mul_le _ _).trans_lt (((mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hy (inv_pos.mpr hr)).trans_eq (mul_inv_cancel₀ hr.ne')))
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one he
  let a := (↑u⁻¹ : R)
  have ha : (1 - e) * a = 1 := by rw [← hu]; exact u.mul_inv
  have hb : ‖a‖ ≤ 1 := by
    by_contra! h
    have h' := (norm_mul_le e a).trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans h) he)
    have alt : a = 1 + e * a := by rw [← ha, sub_mul, one_mul, sub_add_cancel]
    have hlt := (norm_add_le_max (1 : R) (e * a)).trans_lt
      (max_lt ((Scale.norm_one_le hn).trans_lt h) h')
    rw [← alt] at hlt
    exact (lt_irrefl _ hlt).elim
  refine ⟨z * a, ?_, (unit_mul hb).trans hz⟩
  have eq : 1 - e = y * z := by unfold e; rw [sub_mul, hx, sub_sub_cancel]
  rwa [← mul_assoc, ← eq]

omit [IsUltrametricDist R] [CompleteSpace R] in
include hn in
private theorem root_inverse {r : ℝ} (hr : 0 < r) (x z : R) {n : ℕ} (hn' : 0 < n)
    (hx : x ^ n * z = 1) (hz : ‖z‖ ≤ (r ^ n)⁻¹) :
    ∃ b : R, x * b = 1 ∧ ‖b‖ ≤ r⁻¹ := by
  have h : IsUnit x := by
    apply IsUnit.of_mul_eq_one (x ^ (n - 1) * z)
    rwa [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn']
  obtain ⟨u, rfl⟩ := h
  refine ⟨↑u⁻¹, u.mul_inv, le_of_pow_le_pow_left₀ hn'.ne' (inv_nonneg.mpr hr.le) ?_⟩
  have he : (↑u⁻¹ : R) ^ n = z := by
    apply (u.isUnit.pow n).mul_right_inj.mp
    rw [hx, ← mul_pow, u.mul_inv, one_pow]
  rwa [← show ‖(↑u⁻¹ : R) ^ n‖ = ‖(↑u⁻¹ : R)‖ ^ n from hn _ hn', he, inv_pow]

end Unit

variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [IsIntegralPerfectoid p O]
  {E F : ℕ → Type} [∀ i, NormedCommRing (E i)]
  [∀ i, NormedCommRing (F i)] [∀ i, IsUltrametricDist (F i)] [∀ i, CompleteSpace (F i)]
  {c : ℝ}

/-- Construct the weights in `glued.perfectoid` from the actual
Laurent boundary equations. We allow the radii to shrink faster
than a geometric progression in the exponent. -/
theorem weights (hc : 0 < c) (hc' : c < 1)
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)
    (hl : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hn : ∀ i, IsPowMul (‖·‖ : F i → ℝ))
    (hpf : ∀ i, ‖(p : F i)‖ ≤ c)
    (ρ : ∀ i, O →+* E i) (hρ : ∀ i x, ‖ρ i x‖ ≤ 1)
    (he : ∀ i x, L i (ρ i x) = R i (ρ (i + 1) x))
    (d : O) (e : ℕ → ℕ) (N : ℕ)
    (hne : ∀ i, N * p ^ (e i) ≤ p ^ (e (i + 1)))
    (hd : ∀ i, ‖L i (ρ i d)‖ ≤ c ^ (p ^ (e i)))
    (hd' : ∀ i, ∃ z : F i, L i (ρ i d) * z = 1 ∧ ‖z‖ ≤ (c ^ (p ^ (e i)))⁻¹) :
    ∀ i, ∃ (a : ∀ j, E j) (b : F i),
      (∀ j, ‖a j‖ ≤ 1) ∧ (∀ j, j ≤ i → L j (a j) = R j (a (j + 1))) ∧
      L i (a i) * b = 1 ∧ ‖b‖ ≤ c⁻¹ ∧ ‖L (i + 1) (a (i + 1))‖ ≤ c ^ N := by
  intro i
  let n := p ^ (e i)
  let m := p ^ (e (i + 1))
  have hn' : 0 < n := pow_pos hp.out.pos _
  obtain ⟨x, hx⟩ := relative (p := p) d (m + n) (e i)
  let z (j) := L j (ρ j d)
  let a (j) := ρ j x
  let y (j) := L j (a j)
  have bound (j k : ℕ) (hkj : k ≤ m + n) (hzk : ‖z j‖ ≤ c ^ k) :
      ‖z j - (y j) ^ n‖ < c ^ k := by
    have h := hx (F j) (hn j) ((L j).comp (ρ j))
      (fun a ↦ (hl _ _).trans (hρ _ _)) ((hpf _).trans_lt hc')
    refine lt_of_le_of_lt h ?_
    have hk : ‖(p : F j)‖ ^ (m + n) ≤ c ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (hpf _) _).trans
        (pow_le_pow_of_le_one hc.le hc'.le hkj)
    exact (mul_le_mul_of_nonneg_left (max_le hzk hk) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (pow_pos hc k) ((hpf _).trans_lt hc'))
  obtain ⟨u, hu, hu'⟩ := hd' i
  obtain ⟨v, hv, hv'⟩ := inverse_near (hn i) (pow_pos hc n) (z i) ((y i) ^ n) u hu hu'
    (bound i n (Nat.le_add_left _ _) (hd _))
  obtain ⟨b, hb, hb'⟩ := root_inverse (hn i) hc (y i) v hn' hv hv'
  refine ⟨a, b, fun j ↦ hρ j x, fun j _ ↦ he j x, hb, hb', ?_⟩
  have hsmall : ‖(y (i + 1)) ^ n‖ ≤ c ^ m := by
    have a₁ := bound (i + 1) m (Nat.le_add_right _ _) (hd _)
    have a₂ : ‖z (i + 1)‖ ≤ c ^ m := hd _
    have a₃ := (ultrametric_sub (z (i + 1)) (z (i + 1) - (y (i + 1)) ^ n)).trans (max_le a₂ a₁.le)
    rwa [sub_sub_cancel] at a₃
  change ‖y (i + 1)‖ ≤ c ^ N
  apply le_of_pow_le_pow_left₀ hn'.ne' (pow_nonneg hc.le N)
  rw [← show ‖(y (i + 1)) ^ n‖ = ‖y (i + 1)‖ ^ n from hn _ _ hn', ← pow_mul]
  exact hsmall.trans (pow_le_pow_of_le_one hc.le hc'.le (hne _))

end ScottishTwenty.Shell
end
