module
public import LocalPerfectoid.Questions.Q20.AffineCollision
import Mathlib.Tactic.Ring

/-! # Iterating the affine law under Swan division -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

open Finset
variable {T : Type} [CommRing T] [Algebra S T] (g : T →ₐ[S] T)
    (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ζ : S) (hz : ζ ^ p = 1) (hv : Associated ((1 - ζ) ^ (p - 1)) (p : S))

local notation "j" => algebraMap S T

variable {R : Type} [CommRing R] [IsReduced R] (ρ : T →+* R) (h₀ : (p : R) = 0)

/-- The chosen affine coordinates are preserved at every iteration. -/
def IsAffine (x : T) := ∃ a : S, g x = j ζ * x + j a

include hz in
omit hp [IsIntegralPerfectoid p S] in
lemma fixed_power {x : T} (hx : IsAffine g ζ x) :
    g ((g x - x) ^ p) = (g x - x) ^ p := by
  obtain ⟨a, ha⟩ := hx
  have he : g (g x - x) = j ζ * (g x - x) := by
    rw [map_sub, ha, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ha]
    ring
  rw [map_pow, he, mul_pow, ← map_pow, hz, map_one, one_mul]

include hg in
omit [IsIntegralPerfectoid p S] in
lemma support_action {y : T} {f : S} (hy : Supported (j f) y) :
    Supported (j f) (g y) := by
    intro z hz
    obtain ⟨t, ht⟩ : ∃ t, g t = z := by
      refine ⟨g^[p - 1] z, ?_⟩
      rw [← Function.iterate_succ_apply' g,
        show (p - 1).succ = p from Nat.sub_add_cancel hp.out.pos, hg]
    have hi : Function.Injective g := Function.LeftInverse.injective
      (show Function.LeftInverse (g^[p - 1]) g by
        intro u; rw [← Function.iterate_succ_apply, show (p - 1).succ =
          p from Nat.sub_add_cancel hp.out.pos, hg])
    have ht' : j f * t = 0 := hi (by rw [map_mul, AlgHom.commutes, ht, hz, map_zero])
    rw [← ht, ← map_mul, hy t ht', map_zero]

include hf hg in
omit [IsIntegralPerfectoid p S] in
lemma affine_quotient [IsReduced T] {x y : T} {a f h : S}
    (hx : g x = j ζ * x + j a)
    (he : j f * y = x * j h) (hy : Supported (j f) y) : IsAffine g ζ y := by
  have hs := support_action g hg hy
  have hs' : Supported (j f) (g y - j ζ * y) := by
    intro z hz
    rw [sub_mul, hs z hz, mul_assoc, hy z hz, mul_zero, sub_self]
  have h₁ : j f * (g y - j ζ * y) = j a * j h := by
    have he' := congrArg g he
    rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, hx] at he'
    rw [mul_sub, mul_left_comm (j f), he, he']
    ring
  have hs'' := support_action g hg hs'
  have hfix : g (g y - j ζ * y) = g y - j ζ * y := by
    apply hs''.cancel hs' (n := 1)
    have e := congrArg g h₁
    rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes] at e
    rw [pow_one, e, h₁]
  obtain ⟨b, hb⟩ := hf _ hfix
  exact ⟨b, by rw [← hb, add_sub_cancel]⟩

omit hp in
lemma displacement {q : ℕ} {d e z : R} (hq : p < q) (he : Supported d e)
    (hz : z ^ q = d ^ p) (hd : d ^ p * e = d * z ^ (q - 1)) : e ^ q = d ^ (q - p) := by
  have hd' : Supported d d := fun _ h ↦ h
  apply (he.pow (show 0 < q by omega)).cancel
    (hd'.pow (show 0 < q - p by omega)) (n := p * q)
  have hq' : p * (q - 1) + p = p * q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 0 < q by omega)]
  rw [pow_mul, ← mul_pow, hd, mul_pow, ← pow_mul, mul_comm (q - 1), pow_mul z,
    hz, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, show q + p * (q - 1) = p * q + (q - p) by omega]

end ScottishTwenty.Vertical
end
