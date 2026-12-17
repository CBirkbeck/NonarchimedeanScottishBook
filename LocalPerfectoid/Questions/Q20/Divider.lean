module
public import LocalPerfectoid.Questions.Q20.KummerTrace

/-! # Integral divisibility of the Kummer divided difference -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer
open Polynomial Finset
open scoped TensorProduct

variable {p : ℕ} (hp : p.Prime) {M : Type*} [CommRing M]

include hp in
lemma reduced_divider (h : (p : M) = 0) (x y : M) :
    ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) = (x - y) ^ (p - 1) := by
  have h' : (p : M[X]) = 0 := by rw [← map_natCast (C : M →+* M[X]), h, map_zero]
  let X' : M[X] := X + C x
  have he : X' - C y = X + C (x - y) := by rw [map_sub, ← add_sub_assoc]
  have hr : IsRegular (X' - C y) := he.symm ▸ (monic_X_add_C _).isRegular
  have ha : ∑ i ∈ range p, X' ^ i * C y ^ (p - 1 - i) = (X' - C y) ^ (p - 1) := by
    apply hr.2
    dsimp only
    rw [geom_sum₂_mul, ← pow_succ, Nat.sub_add_cancel hp.pos]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (X' - C y) (C y)
    rw [sub_add_cancel, h', zero_mul, zero_mul, zero_mul, add_zero] at hr
    exact sub_eq_iff_eq_add.mpr hr
  have hb := congrArg (evalRingHom (0 : M)) ha
  rw [RingHom.map_geom_sum₂, map_pow, map_sub] at hb
  simpa [X'] using hb

include hp in
lemma divider (x y c : M) (hs : c ∣ x - y) (hc : c ^ (p - 1) ∣ (p : M)) :
    c ^ (p - 1) ∣ ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) := by
  let I := Ideal.span {c ^ (p - 1)}
  let q := Ideal.Quotient.mk I
  have h : (p : M ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [RingHom.map_geom_sum₂, reduced_divider hp h, ← map_sub, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hs _))

include hp in
lemma divider_linear {S : Type*} [CommRing S] [Algebra S M] (x z : M) (a c : S)
    (hx : x = algebraMap S M a + algebraMap S M c * z)
    (hc : c ^ (p - 1) ∣ (p : S)) (f : M →ₗ[S] M) :
    algebraMap S M (c ^ (p - 1)) ∣ ∑ i ∈ range p, x ^ i * f (x ^ (p - 1 - i)) := by
  let T := TensorProduct S M M
  let l : M →ₐ[S] T := Algebra.TensorProduct.includeLeft
  let r : M →ₐ[S] T := Algebra.TensorProduct.includeRight
  let j := algebraMap S T
  have hs : j c ∣ l x - r x := by
    refine ⟨l z - r z, ?_⟩
    rw [hx, map_add, map_mul, map_add, map_mul, l.commutes, l.commutes, r.commutes, r.commutes,
      add_sub_add_left_eq_sub, mul_sub]
  have hc' : j c ^ (p - 1) ∣ (p : T) := by
    simpa only [map_pow, map_natCast] using map_dvd j hc
  obtain ⟨w, hw⟩ := divider hp (l x) (r x) (j c) hs hc'
  let F : T →ₗ[S] M := TensorProduct.lift ((LinearMap.mul S M).comp f).flip
  have he (u v : M) : F (l u * r v) = u * f v := by
    change F ((u ⊗ₜ[S] 1) * (1 ⊗ₜ[S] v)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact mul_comm _ _
  replace hw := congrArg F hw
  rw [← map_pow, ← Algebra.smul_def, map_smul, Algebra.smul_def, map_sum] at hw
  simp only [← map_pow l, ← map_pow r, he] at hw
  exact ⟨F w, hw⟩

end ScottishTwenty.Kummer
end
