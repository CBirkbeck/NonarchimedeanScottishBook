module
public import LocalPerfectoid.Questions.Q20.WildStage
public import Mathlib.Algebra.Polynomial.Coeff

/-! # Lifting a fixed element with a bounded loss of precision -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation.Wild
open Polynomial Finset Kummer TauCeti.Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {T S G B : Type} [CommRing T] [CommRing S]
    [Group G] [Fintype G] [MulSemiringAction G T] [Algebra S T]
    [Algebra.IsInvariant S T G]
local notation "j" => algebraMap S T

private lemma linear_coeff (q m : ℕ) (hq : 0 < q) (z : T) :
    ((1 + C z * X ^ q) ^ m).coeff q = m * z := by
  induction m with
  | zero => simp [coeff_one, hq.ne']
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, ih, ← mul_assoc, coeff_mul_X_pow',
    ite_eq_left le_rfl,
      Nat.sub_self, coeff_mul_C, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_mul,
      eval_pow, eval_X,
      zero_pow hq.ne', mul_zero, add_zero, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]

private lemma orbit_coeff (z : T) (n : ℕ) : ∃ a : S,
    j a = (∏ s : G, ((1 : T[X]) + C (s • z) * X)).coeff n := by
  let F := ∏ s : G, ((1 : T[X]) + C (s • z) * X)
  apply Algebra.IsInvariant.isInvariant (G := G)
  intro t
  let u := MulSemiringAction.toRingHom G T t
  have hu : F.map u = F := by
    unfold F
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_X, map_C]
    change (∏ s : G, ((1 : T[X]) + C (t • s • z) * X)) = _
    simp only [← mul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft t) (fun s ↦ (1 : T[X]) + C (s • z) * X)
  change u (F.coeff n) = _
  rw [← coeff_map, hu]

variable [IsIntegralPerfectoid p S] {a m : ℕ} (hc : Fintype.card G = p ^ a * m) (hm : ¬p ∣ m)

include hc hm in
lemma fixed_power (K : Ideal T) (hK : (p : T) ∈ K) (z : T)
    (hz : ∀ s : G, s • z - z ∈ K) : ∃ b : S, z ^ (p ^ a) - j b ∈ K := by
  let r := Ideal.Quotient.mk K
  cases subsingleton_or_nontrivial (T ⧸ K) with
  | inl ht => exact ⟨0, Ideal.Quotient.eq.mp (ht.elim _ _)⟩
  | inr ht =>
    have : CharP (T ⧸ K) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
      (by rw [← map_natCast r]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hK)
    have hf (s : G) : r (s • z) = r z := Ideal.Quotient.eq.mpr (hz s)
    obtain ⟨b, hb⟩ := orbit_coeff (S := S) (G := G) z (p ^ a)
    have he : r (j b) = m * (r z) ^ (p ^ a) := by
      rw [hb, ← coeff_map, Polynomial.map_prod]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_X, map_C, hf,
        prod_const, card_univ, hc]
      rw [pow_mul, add_pow_char_pow, one_pow, mul_pow, ← map_pow, linear_coeff _ _
        (pow_pos hp.out.pos _)]
    have hm' : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hm (by rw [h]; exact dvd_zero _))
    have hu : IsUnit (m : S) := Tame.unit_order hm' (hp.out.coprime_iff_not_dvd.mpr hm).symm
    refine ⟨(hu.unit⁻¹).val * b, Ideal.Quotient.eq.mp ?_⟩
    change r _ = r _
    rw [map_pow, map_mul, map_mul, he, ← mul_assoc, ← map_natCast r, ← map_natCast j, ← map_mul,
      ← map_mul,
      hu.val_inv_mul, map_one, map_one, one_mul]

variable [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B]
    (D : Scale p S) (hB : IsUnit (algebraMap T B (algebraMap S T (D.t 0))))

include hc hm hB in
theorem fixed_root_at (e n : ℕ) (z : T) (hz : ∀ s : G, s • z - z ∈ stage D T e (n + a)) :
    Good (p ^ n) (j (D.t (e + a))) z := by
  obtain ⟨b, hb⟩ := fixed_power (S := S) hc hm _ (p_mem D e (n + a)) z hz
  obtain ⟨y, hy⟩ := hb 1
  rw [mul_one] at hy
  obtain ⟨D₀⟩ := data_of_integral p S
  obtain ⟨x, c, hx⟩ := Fourier.Deep.approx_pow D₀ b (n + a)
  have hx' : j (D.t e) ∣ j b - (j x) ^ (p ^ (n + a)) := by
    rw [← hx, map_add, map_pow, map_mul, map_natCast, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (divides D e) _
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq hp.out y (j x) (n + a)
  have hh : j (D.t e) ∣ z ^ (p ^ a) - (y + j x) ^ (p ^ (n + a)) := by
    rw [hw, show z ^ (p ^ a) - (y ^ (p ^ (n + a)) + (j x) ^ (p ^ (n + a)) + (p : T) * y * j x * w) =
      (z ^ (p ^ a) - j b - y ^ (p ^ (n + a))) + (j b - (j x) ^ (p ^ (n + a))) - (p : T) *
      (y * j x * w) by ring]
    exact dvd_sub (dvd_add hy hx') (dvd_mul_of_dvd_left (divides D e) _)
  refine ⟨y + j x, ?_⟩
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero a hp.out.ne_zero)
    (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap T B) (divides_zero D (e + a))) hB)).mp
  rw [← map_pow, Scale.shift]
  let I := Ideal.span {j (D.t e)}
  let r := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  cases subsingleton_or_nontrivial (T ⧸ I) with
  | inl ht => exact Ideal.Quotient.eq_zero_iff_mem.mp (ht.elim _ _)
  | inr ht =>
    have : CharP (T ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (divides D e)))
    rw [pow_add, pow_mul] at hh
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = 0
    rw [map_pow, map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, sub_eq_zero]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hh)

include hc hm in
theorem fixed_root (hu : IsUnit (p : B)) (E : Data p S) (e n : ℕ) (z : T)
    (hz : ∀ s : G, s • z - z ∈ stage (ofData E) T e (n + a)) :
    Good (p ^ n) (j (E.t (e + a))) z :=
  fixed_root_at hc hm (ofData E) (Tame.regular E j hu 0) e n z hz

end ScottishTwenty.Separation.Wild
end
