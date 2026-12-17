module

public import LocalPerfectoid.Questions.Q30.RangeFactor
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Uniform division by a factor after taking a remainder

Choose the denominator before the input remainder. The same polynomial
divides the cleared modulus and every cleared remainder passing the
square test. This survives evaluation into an arbitrary commutative ring.
An extra scalar can be included after the denominator has been chosen.
-/

@[expose] public section
namespace ScottishThirty.QuadraticFactor
open Polynomial

section Single
variable {R K D : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing D]

theorem factor_denominator (P : R[X]) {q : K[X]} (hm : q.Monic)
    (hp : q ∣ P.map (algebraMap R K)) :
    ∃ (c : R) (a : R[X]), c ≠ 0 ∧
      a.map (algebraMap R K) = C (algebraMap R K (c ^ 2)) * q ∧
      a ∣ C (c ^ 4) * P ∧
      ∀ f : R[X], f.natDegree ≤ P.natDegree →
        q ^ 2 ∣ (f.map (algebraMap R K)) ^ 2 → a ∣ C (c ^ 4) * f := by
  obtain ⟨c,a,hc,ha,hdiv⟩ := square_denominator R hm (P.natDegree + 1)
  refine ⟨c,a,hc,ha,hdiv P (Nat.lt_succ_self _) hp,fun f hf hd ↦ ?_⟩
  exact hdiv f (Nat.lt_succ_of_le hf)
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd)

omit [IsDomain R] in
theorem scale_divisor {a f : R[X]} {c : R} (h : a ∣ C (c ^ 4) * f) (s : R) :
    a * C (s ^ 2) ∣ C ((c*s) ^ 4) * f := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g * C (s ^ 2),?_⟩
  rw [mul_pow,_root_.map_mul,mul_right_comm _ _ f,hg,show s ^ 4 = s ^ 2 * s ^ 2 by ring,
    _root_.map_mul]
  ring

theorem factor_denominator_scaled (P : R[X]) {q : K[X]} (hm : q.Monic)
    (hp : q ∣ P.map (algebraMap R K)) :
    ∃ (c : R) (a : R[X]), c ≠ 0 ∧ ∀ s : R,
      (a * C (s ^ 2)).map (algebraMap R K) = C (algebraMap R K ((c*s) ^ 2)) * q ∧
      a * C (s ^ 2) ∣ C ((c*s) ^ 4) * P ∧
      ∀ f : R[X], f.natDegree ≤ P.natDegree →
        q ^ 2 ∣ (f.map (algebraMap R K)) ^ 2 → a * C (s ^ 2) ∣ C ((c*s) ^ 4) * f := by
  obtain ⟨c,a,hc,ha,hp',hf⟩ := factor_denominator P hm hp
  refine ⟨c,a,hc,fun s ↦ ⟨?_,scale_divisor hp' s,fun f h hd ↦ scale_divisor (hf f h hd) s⟩⟩
  rw [Polynomial.map_mul,ha,map_C,mul_pow,_root_.map_mul,_root_.map_mul,mul_right_comm]

omit [IsDomain R] in
theorem factor_division (E : R[X] →+* D) {P f a : R[X]} {c : R}
    (hp : a ∣ C (c ^ 4) * P) (hf : a ∣ C (c ^ 4) * f)
    {x h : D} (hx : x = E P * h + E f) :
    E a ∣ E (C (c ^ 4)) * x := by
  rw [hx,mul_add,← mul_assoc,← _root_.map_mul,← _root_.map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (map_dvd E hp) _) (map_dvd E hf)

theorem eval_factor_denominator (P : R[X]) {q : K[X]} (hm : q.Monic)
    (hp : q ∣ P.map (algebraMap R K)) (E : R[X] →+* D) :
    ∃ (c : R) (a : R[X]), c ≠ 0 ∧
      a.map (algebraMap R K) = C (algebraMap R K (c ^ 2)) * q ∧
      ∀ (f : R[X]) (x h : D), f.natDegree ≤ P.natDegree →
        q ^ 2 ∣ (f.map (algebraMap R K)) ^ 2 → x = E P * h + E f →
        E a ∣ E (C (c ^ 4)) * x := by
  obtain ⟨c,a,hc,ha,hp',hf⟩ := factor_denominator P hm hp
  exact ⟨c,a,hc,ha,fun f _ _ h hd ↦ factor_division E hp' (hf f h hd)⟩

end Single

section BaseChange
variable {S R L K : Type*} [CommRing S] [IsDomain S] [CommRing R]
  [Field L] [Field K] [Algebra S L] [IsFractionRing S L]
  (σ : S →+* R) (ι : R →+* K) (τ : L →+* K)
  (hcomm : ι.comp σ = τ.comp (algebraMap S L))

omit [IsFractionRing S L] in
include hcomm in
private theorem quotient_map {q : L[X]} (hm : q.Monic) {c : S} {d : ℕ}
    (hd : ∀ p : S[X], p.natDegree < d →
      C (algebraMap S L c) * (p.map (algebraMap S L) /ₘ q) ∈
        (mapRingHom (algebraMap S L)).range)
    (f : R[X]) (hf : f.natDegree < d) :
    C (ι (σ c)) * (f.map ι /ₘ q.map τ) ∈ (mapRingHom ι).range := by
  let M := divByMonicHom (q.map τ)
  have he : f.map ι = ∑ n ∈ Finset.range d, ι (f.coeff n) • X ^ n := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,smul_eq_C_mul]
  change C _ * M (f.map _) ∈ _
  rw [he,_root_.map_sum,Finset.mul_sum]
  apply Subring.sum_mem
  intro n hn
  rw [map_smul,smul_eq_C_mul,mul_left_comm]
  refine Subring.mul_mem _ ⟨C (f.coeff n),map_C ι⟩ ?_
  obtain ⟨g,hg⟩ := hd (X ^ n) (by rw [natDegree_X_pow]; exact Finset.mem_range.mp hn)
  change g.map (algebraMap S L) = _ at hg
  refine ⟨g.map σ,?_⟩
  change (g.map σ).map ι = C (ι (σ c)) * (X ^ n /ₘ q.map τ)
  have e : ι (σ c) = τ (algebraMap S L c) := DFunLike.congr_fun hcomm c
  rw [map_map,hcomm,← map_map,hg,Polynomial.map_mul,map_C,map_divByMonic τ hm,e]
  simp only [Polynomial.map_pow,map_X]

include hcomm in
/-- Clear over the smaller coefficient domain, even for inputs over R.
The extension needs no integrality or characteristic assumption. -/
theorem factor_denominator_baseChange (hinj : Function.Injective ι) (P : R[X])
    {q : L[X]} (hm : q.Monic) (hp : q.map τ ∣ P.map ι) :
    ∃ (c : S) (a : S[X]), c ≠ 0 ∧
      a.map (algebraMap S L) = C (algebraMap S L (c ^ 2)) * q ∧
      a.map σ ∣ C (σ (c ^ 4)) * P ∧
      ∀ f : R[X], f.natDegree ≤ P.natDegree →
        (q.map τ) ^ 2 ∣ (f.map ι) ^ 2 → a.map σ ∣ C (σ (c ^ 4)) * f := by
  obtain ⟨c,hc,⟨a,ha⟩,hd⟩ := division_denominator S q (P.natDegree + 1)
  change a.map (algebraMap S L) = C (algebraMap S L c) * q at ha
  have hdiv (f : R[X]) (hf : f.natDegree ≤ P.natDegree) (h : q.map τ ∣ f.map ι) :
      (C c * a).map σ ∣ C (σ (c ^ 4)) * f := by
    obtain ⟨y,hy⟩ := quotient_map σ ι τ hcomm hm hd f (Nat.lt_succ_of_le hf)
    change y.map ι = C (ι (σ c)) * (f.map ι /ₘ q.map τ) at hy
    obtain ⟨z,hz⟩ := h
    rw [hz,mul_divByMonic_cancel_left _ (hm.map τ)] at hy
    have he : (a.map σ).map ι = C (ι (σ c)) * q.map τ := by
      rw [map_map,hcomm,← map_map,ha,Polynomial.map_mul,map_C,
        show ι (σ c) = τ (algebraMap S L c) from DFunLike.congr_fun hcomm c]
    refine ⟨C (σ c) * y,?_⟩
    apply Polynomial.map_injective ι hinj
    simp only [Polynomial.map_mul,map_C,he,hy,hz,Polynomial.map_pow,_root_.map_pow]
    ring
  refine ⟨c,C c * a,hc,?_,hdiv P le_rfl hp,fun f hf h ↦ hdiv f hf
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h)⟩
  rw [Polynomial.map_mul,map_C,ha,_root_.map_pow,_root_.map_pow,sq,mul_assoc]

end BaseChange
end ScottishThirty.QuadraticFactor
