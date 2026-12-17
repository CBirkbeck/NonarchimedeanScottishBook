module

public import LocalPerfectoid.Questions.Q25.Orbit

/-! # Descent of a single Frobenius approximation

A trace identity at a chosen scalar converts one p-th root upstairs
to an invariant p-th root at a slightly weaker precision. The cost is
independent of the size of the group.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open TauCeti

variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

theorem congruent_roots (t a b : R) (ht : t ∣ (p : R)) :
    t ∣ (a - b) ^ p ↔ t ∣ a ^ p - b ^ p := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.powMk p (show (p : R) ∈ I from Ideal.mem_span_singleton.mpr ht)
  have e : q (a - b) = q a - q b := map_sub q a b
  have he : Ideal.Quotient.mk I ((a - b) ^ p) = Ideal.Quotient.mk I (a ^ p - b ^ p) := by
    rw [map_sub]
    simpa only [q, Ideal.Quotient.powMk_apply] using e
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, he]

variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G R]

theorem trace_root (s c : R) (hs : ∀ g : G, g • s = s) (hr : IsLeftRegular s)
    (hd : (s ^ 2) ^ p ∣ (p : R))
    (hc : (∑ g : G, g • c) = s)
    (hdiv : ∀ z : R, (s ^ 2) ^ p ∣ z ^ p → s ^ 2 ∣ z)
    (x : R) (hx : ∀ g : G, g • x = x) (y : R) (hy : (s ^ 2) ^ p ∣ x - y ^ p) :
    ∃ z, (∀ g : G, g • z = z) ∧ s ^ p ∣ x - z ^ p := by
  have hgy (g : G) : s ^ 2 ∣ g • y - y := by
    apply hdiv
    rw [congruent_roots p _ _ _ hd]
    have hg := map_dvd (MulSemiringAction.toRingHom G R g) hy
    simp only [map_pow, map_sub, MulSemiringAction.toRingHom_apply, hx, hs] at hg
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hy hg
  let u := ∑ g : G, g • (c * y)
  have hu (h : G) : h • u = u := by
    unfold u
    simp only [Finset.smul_sum, smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G ↦ g • (c * y))
  have hv : s ^ 2 ∣ u - s * y := by
    unfold u
    conv_rhs => rw [← hc, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro g _
    rw [smul_mul', ← mul_sub]
    exact dvd_mul_of_dvd_right (hgy g) _
  obtain ⟨v, hv⟩ := hv
  let z := y + s * v
  have hz : s * z = u := by
    rw [show u = _ from sub_eq_iff_eq_add.mp hv]
    unfold z
    ring
  have hf (g : G) : g • z = z := by
    apply hr
    change s * (g • z) = s * z
    rw [← hs g, ← smul_mul', hs, hz, hu]
  have hsub : s ∣ z - y := ⟨v, add_sub_cancel_left y (s * v)⟩
  have hsp : s ^ p ∣ (s ^ 2) ^ p := pow_dvd_pow_of_dvd (dvd_pow_self _ two_ne_zero) _
  have hdiff := (congruent_roots p (s ^ p) z y (hsp.trans hd)).mp
    (pow_dvd_pow_of_dvd hsub p)
  exact ⟨z, hf, by simpa only [sub_sub_sub_cancel_right] using dvd_sub (hsp.trans hy) hdiff⟩

end ScottishTwentyFive.Eventual
end
