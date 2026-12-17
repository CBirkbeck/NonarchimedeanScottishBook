module

public import LocalPerfectoid.Questions.Q25.FieldExtension
public import LocalPerfectoid.Questions.Q25.Orbit
public import Mathlib.Algebra.Ring.GeomSum

/-! # Displacement by automorphisms of perfectoid fields

An automorphism acting trivially modulo a pseudouniformizer dividing
p acts trivially on the field. This gives integral coefficients for
cutting out the identity in the group action with arbitrarily small loss.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

theorem congruence_gain {R : Type} [CommRing R] (p : ℕ) (h : ∀ x : R, ∃ y, (p : R) ∣ x - y ^ p)
    (s : R →+* R) (t : R) (ht : t ∣ (p : R)) (hs : ∀ x, t ∣ x - s x) :
    ∀ n : ℕ, ∀ x : R, t ^ n ∣ x - s x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    obtain ⟨y, z, hz⟩ := h x
    have hy : t ^ (n + 1) ∣ y ^ p - (s y) ^ p := by
      rw [pow_succ', ← geom_sum₂_mul]
      exact mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (hs y)).mpr
        (ht.trans (dvd_mul_right ..))) (ih y)
    have he : x - s x = y ^ p - (s y) ^ p + (p : R) * (z - s z) := by
      rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul, map_natCast, map_pow]
      ring
    rw [he, pow_succ']
    exact dvd_add (by rw [pow_succ'] at hy; exact hy) (mul_dvd_mul ht (ih z))

variable (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
  [IsUltrametricDist L] [CompleteSpace L] [IsPerfectoidField p L]

include p in
/-- Displacement arbitrarily close to the unit sphere, including for wild inertia. -/
theorem displacement (s : L ≃+* L) (hs : Continuous s) (hi : Continuous s.symm)
    (hn : ¬ ∀ u, s u = u) (t : powerBoundedSubring L) (ht : IsPseudoUniformizer (t : L))
    (hd : t ∣ (p : powerBoundedSubring L)) :
    ∃ u v c : powerBoundedSubring L, s (u : L) = (v : L) ∧ c * (u - v) = t := by
  have hmap := map_powerBoundedSubring s hs hi
  let e : powerBoundedSubring L →+* powerBoundedSubring L :=
    (s.toRingHom.comp (powerBoundedSubring L).subtype).codRestrict (powerBoundedSubring L)
      fun x ↦ hmap.le (Subring.mem_map.mpr ⟨_, x.property, rfl⟩)
  suffices ∃ u, ¬ t ∣ u - e u by
    obtain ⟨u, hu⟩ := this
    have : (u - e u) ∣ t := by
      rw [powerBoundedSubring.dvd_iff_norm_le] at *
      exact le_of_not_ge hu
    obtain ⟨c, hc⟩ := this
    exact ⟨u, e u, c, rfl, (mul_comm _ _).trans hc.symm⟩
  by_contra! he
  have hfix (u : powerBoundedSubring L) : s (u : L) = u := by
    have ht' := (isPseudoUniformizer_iff_norm_lt_one.mp ht).2
    by_contra hne
    obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) ht'
    have hv := congruence_gain p IsPerfectoidTateRing.exists_natCast_dvd_sub_pow e t hd he n u
    rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_pow, norm_pow] at hv
    exact hlt.not_ge hv
  apply hn
  intro x
  by_cases h : ‖x‖ ≤ 1
  · exact hfix ⟨x, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr h)⟩
  · have hx : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
    have e' : s x⁻¹ = x⁻¹ :=
      hfix ⟨x⁻¹, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hx)⟩
    rw [map_inv₀, inv_inj] at e'
    exact e'

end ScottishTwentyFive.Eventual
end
