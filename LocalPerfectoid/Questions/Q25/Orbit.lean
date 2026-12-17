module

public import LocalPerfectoid.Questions.Q25.Precision
public import LocalPerfectoid.Questions.Q03.InvariantFixed

/-! # A finite group descent argument at a moving level

Work in the integral ring at a single sufficiently late stage. The
polynomial invariant construction from Problem 3 does not require the
order of the acting group to be prime to the residue characteristic.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open LocalPerfectoid.ScottishBook.InvariantRoots

section Algebra

variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

omit hp in
theorem deep_approx (τ : R →+* R) (t : R) (ht : τ t = t)
    (H : ∀ x, ∃ m : ℕ, ∃ y, t ∣ (τ ^ m) x - y ^ p) (x : R) (k : ℕ) :
    ∃ m : ℕ, ∃ y, t ∣ (τ ^ m) x - y ^ (p ^ k) := by
  induction k with
  | zero => exact ⟨0, x, by rw [pow_zero p, pow_one]; change t ∣ x - x; simp⟩
  | succ k ih =>
    obtain ⟨m, z, hz⟩ := ih
    obtain ⟨n, y, hy⟩ := H z
    refine ⟨n + m, y, ?_⟩
    have he := map_dvd (τ ^ n) hz
    rw [map_sub, map_pow, show (τ ^ n) t = t by rw [RingHom.coe_pow, iterate_fixed ht]] at he
    rw [pow_add, pow_succ' p, pow_mul]
    change t ∣ (τ ^ n) ((τ ^ m) x) - (y ^ p) ^ (p ^ k)
    simpa only [sub_add_sub_cancel] using dvd_add he (hy.trans
      (sub_dvd_pow_sub_pow _ _ (p ^ k)))

variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G R]

local notation "k" => multiplicity p (Fintype.card G)
local notation "N" => p ^ (k + 1)

/-- Extract an invariant approximation from one sufficiently high power
congruence. The denominator is independent of the orbit. -/
theorem orbit (t : R) (ht : t ^ N ∣ (p : R)) (hfix : ∀ g : G, g • t = t)
    (hc : ∀ z : R, t ^ N ∣ z ^ N → t ∣ z)
    (x y : R) (hx : ∀ g : G, g • x = x) (hy : t ^ N ∣ x - y ^ N) :
    ∃ z : R, (∀ g : G, g • z = z) ∧ t ∣ x - z ^ p := by
  have htp := dvd_pow_self t (pow_ne_zero (k + 1) hp.out.ne_zero)
  have hgy (g : G) : t ∣ g • y - y := by
    apply hc
    let q := Ideal.Quotient.mk (Ideal.span {t ^ N})
    have hp0 : (p : R ⧸ Ideal.span {t ^ N}) = 0 := by
      rw [← map_natCast q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ht)
    have hg := map_dvd (MulSemiringAction.toRingHom G R g) hy
    simp only [map_pow, map_sub, MulSemiringAction.toRingHom_apply, hfix, hx] at hg
    have he : t ^ N ∣ (g • y) ^ N - y ^ N := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub hy hg
    have hq : q ((g • y) ^ N - y ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr he)
    rw [map_sub, map_pow, map_pow] at hq
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {t ^ N})).mp
    change q _ = 0
    rw [map_pow, map_sub]
    rw [← zero_dvd_iff, ← hp0, hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow
      (Commute.all _ _) (k + 1), hp0, zero_dvd_iff]
    exact hq
  obtain ⟨z, hz, hz'⟩ := invariant_approximation p G t y (htp.trans ht) hgy
  refine ⟨z, hz, ?_⟩
  have hy' := htp.trans hy
  rw [pow_succ, pow_mul] at hy'
  simpa only [sub_add_sub_cancel] using
    dvd_add hy' (hz'.trans (sub_dvd_pow_sub_pow _ z p))

/-- No division by the group order occurs. It suffices for the transition
to preserve the subring of invariants. -/
theorem orbit_descent {S : Type} [CommRing S] (σ : S →+* S) (τ : R →+* R)
    (q : S →+* R) (hq : Injective q) (hfix : ∀ a (g : G), g • q a = q a)
    (hs : ∀ y, (∀ g : G, g • y = y) → ∃ a, q a = y)
    (hc : ∀ a, q (σ a) = τ (q a)) (t : S) (he : σ t = t)
    (ht : (q t) ^ N ∣ (p : R)) (hu : IsLeftRegular (q t))
    (hr : ∀ z : R, (q t) ^ N ∣ z ^ N → q t ∣ z)
    (H : ∀ x, ∃ m : ℕ, ∃ y, (q t) ^ N ∣ (τ ^ m) x - y ^ p) :
    ∀ a, ∃ m : ℕ, ∃ b, t ∣ (σ ^ m) a - b ^ p := by
  intro a
  have ht' : τ (q t ^ N) = q t ^ N := by rw [map_pow, ← hc, he]
  obtain ⟨m, y, hy⟩ := deep_approx p τ _ ht' H (q a) (k + 1)
  have hcomm (d : ℕ) : (τ ^ d) (q a) = q ((σ ^ d) a) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', pow_succ' σ]
      exact (congrArg τ ih).trans (hc _).symm
  rw [hcomm] at hy
  obtain ⟨z, hz, hd⟩ := orbit p G (q t) ht (hfix _) hr _ y (hfix _) hy
  obtain ⟨b, rfl⟩ := hs z hz
  rw [← map_pow, ← map_sub] at hd
  obtain ⟨u, hu'⟩ := hd
  have huf (g : G) : g • u = u := by
    apply hu
    have e := hfix ((σ ^ m) a - b ^ p) g
    rw [hu', smul_mul', hfix] at e
    exact e
  obtain ⟨v, rfl⟩ := hs u huf
  exact ⟨m, b, v, hq (hu'.trans (map_mul _ _ _).symm)⟩

end Algebra
end ScottishTwentyFive.Eventual
end
