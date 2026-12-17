module
public import LocalPerfectoid.Questions.Q20.ScaleCut

/-! # A controlled Koszul relation on two Laurent charts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open ScottishNine.Laurent Topology

variable {A : Type} [NormedCommRing A] [CompleteSpace A] [IsTateRing A]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (u : Scale A c) (ha : IsPowMul (‖·‖ : A → ℝ))
    (n : ℕ) (y z : A)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (u.u : A) = c → c ^ n < max (v y) (v z))

private lemma inv_square {B : Type} [NormedCommRing B] {a b : B} (he : a * b = 1)
    (hle : ‖b‖ ≤ c⁻¹ ^ n) : a ^ 2 * b ^ 2 = 1 ∧ ‖b ^ 2‖ ≤ c⁻¹ ^ (2 * n) := by
  rw [← mul_pow, he, one_pow, Nat.mul_comm 2 n, pow_mul]
  exact ⟨rfl, (norm_pow_le' _ (by decide : 0 < 2)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hle _)⟩

include p ha hc hc' h in
/-- The lower bound gives a Laurent cover on whose two sides the two
squares have controlled inverses, respectively. -/
theorem square_cut :
    ∃ (B C E : Type) (_ : NormedCommRing B) (_ : NormedCommRing C) (_ : NormedCommRing E)
      (_ : IsUltrametricDist B) (_ : IsUltrametricDist C)
      (l : A →+* B) (r : A →+* C) (s : B →+* E) (t : C →+* E) (b : B) (d : C),
      StrictCut l r s t ∧ l z ^ 2 * b = 1 ∧ r y ^ 2 * d = 1 ∧
      ‖b‖ ≤ c⁻¹ ^ (2 * n) ∧ ‖d‖ ≤ c⁻¹ ^ (2 * n) ∧
      (∀ x, ‖x‖ = max ‖l x‖ ‖r x‖) ∧ (∀ x, ‖s x‖ ≤ ‖x‖) ∧ (∀ x, ‖t x‖ ≤ ‖x‖) ∧
      ∀ z : E, ∃ x y, s x - t y = z ∧ ‖x‖ ≤ c⁻¹ ^ 2 * ‖z‖ ∧ ‖y‖ ≤ c⁻¹ ^ 2 * ‖z‖ := by
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, l, r, s, t, v, H, hpB, he, hy, ⟨d, hd, hd'⟩, hn, hs, ht,
    hdiff⟩ :=
    scale_cut p hc hc' u ha n y
  have hL : ∀ α : MulRingSeminorm B, IsNonarchimedean α → Continuous α →
      (∀ b : powerBoundedSubring B, α (b : B) ≤ 1) → α (v.u : B) = c → c ^ n < α (l z) := by
    intro α hna hcont hpb hval
    obtain ⟨hna', hcont', hpb', hval'⟩ := u.pull v l he H.cl hna hcont hpb hval
    have hh := h _ hna' hcont' hpb' hval'
    rw [MulRingSeminorm.comp_apply, MulRingSeminorm.comp_apply] at hh
    refine (lt_max_iff.mp hh).resolve_left (not_lt_of_ge ?_)
    have hratio : IsPowerBounded (l y * (↑(v.u ^ n)⁻¹ : B)) := by
      apply IsPowerBounded.of_norm_le_one
      apply (norm_mul_le _ _).trans
      have hw := v.zpow_le hpB (-(n : ℤ))
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hw
      exact (mul_le_mul hy hw (norm_nonneg _) (pow_nonneg hc.le _)).trans
        (mul_inv_cancel₀ (pow_ne_zero _ hc.ne')).le
    have hs := hpb ⟨_, mem_powerBoundedSubring.mpr hratio⟩
    change α (l y * (↑(v.u ^ n)⁻¹ : B)) ≤ 1 at hs
    have hh' := mul_le_of_le_one_left (apply_nonneg α (↑(v.u ^ n) : B)) hs
    rwa [← map_mul, mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, map_pow,
      hval] at hh'
  obtain ⟨b, hb, hb'⟩ := shell_inverse p hc hc' v hpB n (l z) hL
  have hz := inv_square n hb hb'
  have hx := inv_square n hd hd'
  exact ⟨B, C, E, _, _, _, inferInstance, inferInstance, l, r, s, t, b ^ 2, d ^ 2, H, hz.1, hx.1,
    hz.2, hx.2, hn, hs, ht, hdiff⟩

private lemma kernel_left {B : Type} [CommRing B] {Y Z a b g : B} (hg : Z * g = 1)
    (he : Y * a + Z * b = 0) : Z * (g * a) = a ∧ -(Y * (g * a)) = b := by
  have h₁ : g * Z = 1 := (mul_comm ..).trans hg
  constructor
  · rw [← mul_assoc, hg, one_mul]

  linear_combination -g * he + b * h₁

include p ha hc hc' h in
/-- Every relation between the squares is a controlled multiple of the
Koszul relation. This estimate has no Laurent splitting loss. -/
theorem shell_syzygy (a b : A) (he : y ^ 2 * a + z ^ 2 * b = 0) :
    ∃ d : A, z ^ 2 * d = a ∧ -(y ^ 2 * d) = b ∧ ‖d‖ ≤ c⁻¹ ^ (2 * n) * max ‖a‖ ‖b‖ := by
  obtain ⟨B, C, E, _, _, _, _, _, l, r, s, t, g, k, H, hg, hk, hg', hk', hn, _⟩ :=
    square_cut p hc hc' u ha n y z h
  have hL : l y ^ 2 * l a + l z ^ 2 * l b = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero] using congrArg l he
  have hR : r z ^ 2 * r b + r y ^ 2 * r a = 0 := by
    rw [add_comm]
    simpa only [map_add, map_mul, map_pow, map_zero] using congrArg r he
  let L := g * l a
  let R := -(k * r b)
  obtain ⟨hl₁, hl₂⟩ := kernel_left hg hL
  obtain ⟨hr₂, hr₁⟩ := kernel_left hk hR
  have hr₁' : r z ^ 2 * R = r a := by rw [show R = -(k * r b) from rfl, mul_neg, hr₁]
  have hr₂' : -(r y ^ 2 * R) = r b := by rw [show R = -(k * r b) from rfl, mul_neg, neg_neg, hr₂]
  have hs : s L = t R := by
    apply (IsUnit.of_mul_eq_one _ (show s (l z ^ 2) * s g = 1 from by
      rw [← map_mul, hg, map_one])).mul_right_inj.mp
    rw [← map_mul, show l z ^ 2 * L = l a from hl₁, map_pow, H.comm, H.comm, ← map_pow, ← map_mul,
      hr₁']
  obtain ⟨d, hd₁, hd₂⟩ := H.glue L R hs
  refine ⟨d, H.sep _ _ ?_ ?_, H.sep _ _ ?_ ?_, ?_⟩
  · rw [map_mul, map_pow, hd₁]; exact hl₁
  · rw [map_mul, map_pow, hd₂, hr₁']
  · rw [map_neg, map_mul, map_pow, hd₁]; exact hl₂
  · rw [map_neg, map_mul, map_pow, hd₂, hr₂']
  rw [hn d, hd₁, hd₂]
  apply max_le
  · exact (norm_mul_le _ _).trans (mul_le_mul hg' ((le_max_left _ _).trans
      ((hn a).ge.trans (le_max_left _ _))) (norm_nonneg _) (by positivity))
  dsimp [R]
  rw [norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul hk' ((le_max_right _ _).trans
    ((hn b).ge.trans (le_max_right _ _))) (norm_nonneg _) (by positivity))

end ScottishTwenty.Shell
end
