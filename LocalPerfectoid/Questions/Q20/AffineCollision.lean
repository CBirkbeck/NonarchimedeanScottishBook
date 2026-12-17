module

public import LocalPerfectoid.Questions.Q20.ScaleLift
public import LocalPerfectoid.Questions.Q20.TailFixed
import Mathlib.Tactic.Ring

/-! # Meeting locus of a cyclic affine coordinate -/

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

lemma collide {v a b : S} (hv : Associated (v ^ (p - 1)) (p : S))
    (x : T) (hb : j a - j v * x ∣ x ^ p - j b) :
    ∃ (m : ℕ) (c : S), j a - j v * x ∣ (x - j c) ^ m := by
  let J := Ideal.span ({j a - j v * x} : Set T)
  let π := Ideal.Quotient.mk J.radical
  have : IsReduced (T ⧸ J.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp J.radical_isRadical
  have ha : π (j a) = π (j v) * π x := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_refl _)))
  have hb' : π x ^ p = π (j b) := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (Ideal.le_radical (Ideal.mem_span_singleton.mpr hb))
  obtain ⟨c, hc⟩ := scalar (π.comp (j)) hv (π x) ha (b := b) hb'
  obtain ⟨m, hm⟩ := Ideal.Quotient.eq.mp (show π x = π (j c) from hc)
  exact ⟨m, c, Ideal.mem_span_singleton.mp hm⟩

include hv in
lemma exponent (T : Type) [CommRing T] [Algebra S T] :
    ∃ m : ℕ, 0 < m ∧ ∀ (a b : S) (x : T),
      algebraMap S T a - algebraMap S T (1 - ζ) * x ∣ x ^ p - algebraMap S T b →
      ∃ c : S, algebraMap S T a - algebraMap S T (1 - ζ) * x ∣ (x - algebraMap S T c) ^ m := by
  by_contra! h
  choose a b x hx hbad using fun n : ℕ ↦ h (n + 1) n.succ_pos
  let v : ℕ → S := fun _ ↦ 1 - ζ
  have hv' : Associated (v ^ (p - 1)) (p : ℕ → S) := by
    have he := hv.map (Pi.constRingHom ℕ S)
    rw [map_pow, map_natCast] at he
    exact he
  choose z hz using hx
  obtain ⟨m, c, d, hd⟩ := collide hv' x (a := a) (b := b) ⟨z, funext hz⟩
  apply hbad m (c m)
  rw [pow_succ _ m]
  exact dvd_mul_of_dvd_left (show algebraMap S T (a m) - algebraMap S T (1 - ζ) * x m ∣
    (x m - algebraMap S T (c m)) ^ m from ⟨d m, congrFun hd m⟩) _

include hg hf in
omit [IsIntegralPerfectoid p S] in
lemma norm_power {x : T} {a : S} (hx : g x = j ζ * x + j a) :
    ∃ b : S, g x - x ∣ x ^ p - j b := by
  let J := Ideal.span ({g x - x} : Set T)
  let π := Ideal.Quotient.mk J
  have hh (n : ℕ) : π (g^[n] x) = π x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : g^[n] (g x) = j ζ * (g^[n] x) + j a := by
        clear ih
        rw [hx]
        induction n with
        | zero => rfl
        | succ m hm =>
          rw [Function.iterate_succ_apply', hm, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
            Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply, he,
        map_add, map_mul, ih, ← map_mul, ← map_add, ← hx]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  obtain ⟨b, hb⟩ := hf _ (Tail.norm g hg x)
  refine ⟨b, Ideal.mem_span_singleton.mp ?_⟩
  change _ ∈ J
  apply Ideal.Quotient.eq.mp
  change π (x ^ p) = π (j b)
  rw [← hb, map_pow, map_prod]
  simp only [hh, prod_const, card_range]

end ScottishTwenty.Vertical
end
