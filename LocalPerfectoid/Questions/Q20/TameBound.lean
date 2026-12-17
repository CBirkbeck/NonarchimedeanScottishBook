module

public import LocalPerfectoid.Questions.Q20.Unscaled
public import LocalPerfectoid.Questions.Q20.TameGeneral

/-! # Tame roots with a uniform exponent in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer Fourier.Deep Polynomial

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] {m : ℕ}
    (p : ℕ) [hp : Fact p.Prime] [IsIntegralPerfectoid p S]

/-- The exponent does not depend on the homomorphism or on the radicand. -/
theorem radical_precision (hs : SwanSeminormal T) (hm : 0 < m) (hc : m.Coprime p) :
    ∃ N : ℕ, ∀ (j : S →+* T) (b : T) (f : S), j f = b ^ m → ∃ y : T, (p : T) ∣ (b - y ^ p) ^ N := by
  have := reduced_of_swan hs
  obtain ⟨D⟩ := data_of_integral p S
  obtain ⟨k, r, hk, he⟩ := indices hm hc
  let l := 2 * k
  obtain ⟨ht, hq⟩ := powers he l (Nat.lt_pow_self hp.out.one_lt).le
  refine ⟨((p ^ (l + 1) + 1) * (k * p) + 1) * p, ?_⟩
  intro j b f hf
  obtain ⟨h, hd, ha⟩ := unscaled D f (l + 1)
  have h₁ := map_dvd j hd
  have h₂ := map_dvd j ha
  rw [map_pow, hf] at h₁
  rw [map_sub, map_pow, hf] at h₂
  obtain ⟨y, hy⟩ := fraction_at (j (D.t 1)) hs hk he ht hq b (j h) 1 h₁ (by rwa [one_mul])
  rw [one_pow, one_mul] at hy
  have hd' := map_dvd j (D.dvd_t 1)
  rw [map_natCast, map_pow, pow_one] at hd'
  exact ⟨y, hd'.trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hy p)⟩

variable [Algebra S T] [Algebra T B] [IsIntegrallyClosedIn T B]
local notation "W" => AdjoinRoot (X ^ m - 1 : S[X])

/-- Fourier descent of the congruence at a regular divisor of p. -/
theorem cyclic_bound (d : T) (hd : d ∣ (p : T)) (hB : IsUnit (algebraMap T B d))
    [IsReduced B] (hs : SwanSeminormal T)
    (g : T →ₐ[S] T) (hm : 0 < m) (hc : m.Coprime p) (hg : ∀ x, g^[m] x = x)
    (fix : ∀ x, g x = x → ∃ s : S, algebraMap S T s = x)
    [IsIntegralPerfectoid p (W)] :
    ∃ N : ℕ, ∀ b : T, ∃ c : T, d ∣ (b - c ^ p) ^ (p ^ N) := by
  have hu : IsUnit (m : T) := by
    rw [← map_natCast (algebraMap S T)]
    exact (unit_order (S := S) hm hc).map _
  obtain ⟨R, _, _, _, _, z, hi, hR, hr, hw, hz⟩ := characters_at d hd hB hm hu
  let L := lattice (m := m) T z
  have hs' : SwanSeminormal L := lattice_swan T z hR
  obtain ⟨N, hN⟩ := radical_precision (S := W) p hs' hm hc
  refine ⟨N, ?_⟩
  intro b
  obtain ⟨φ, x, f, _, hx, hf⟩ := orbit_radical g hm hg fix z hw hz hu b
  obtain ⟨y, hy⟩ := hN φ x f hf
  obtain ⟨c, hc⟩ := sum_lattice z hz hi hs y
  refine ⟨c, hr _ ?_⟩
  rw [map_pow, map_sub, map_pow, hc, ← hx]
  refine sum_error x.val y.val ?_
  intro i
  let e := (Pi.evalRingHom (fun _ : Fin m ↦ R) i).comp L.val.toRingHom
  have h := map_dvd e hy
  rw [map_natCast, map_pow, map_sub, map_pow] at h
  exact h

end ScottishTwenty.Tame
end
