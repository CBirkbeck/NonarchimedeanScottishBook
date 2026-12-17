module
public import LocalPerfectoid.Questions.Q20.WildStage

/-! # Weighted traces over a coset set, with errors in an invariant ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation.Wild
open Finset Function Kummer

variable {p : ℕ} [hp : Fact p.Prime] {T G : Type} [CommRing T]
    [Group G] [MulSemiringAction G T] (K : Ideal T)
    (hK : ∀ s : G, ∀ x ∈ K, s • x ∈ K)

include hK in
private lemma coset_fixed (H : Subgroup G) [Fintype (G ⧸ H)]
    (r : (G ⧸ H) → G) (hr : ∀ i, (↑(r i) : G ⧸ H) = i)
    (z : T) (hz : ∀ s ∈ H, s • z - z ∈ K) (s : G) :
    s • (∑ i, r i • z) - (∑ i, r i • z) ∈ K := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm s
  rw [smul_sum, ← Equiv.sum_comp e (fun i ↦ r i • z), ← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  have he : (↑(r (e i)) : G ⧸ H) = ↑(s * r i) := by
    rw [hr]
    exact congrArg (fun u : G ⧸ H ↦ s • u) (hr i).symm
  rw [← mul_smul]
  simpa only [smul_sub, ← mul_smul, mul_inv_cancel_left] using
    hK (r (e i)) _ (hz _ (QuotientGroup.eq.mp he))

include hK in
private lemma fixed_scaled (H : Subgroup G) (d : T) (hd : ∀ s ∈ H, ∀ x : T, d * (x - s • x) ∈ K)
    (m : ℕ) (hm : 2 ≤ m) (x : T) (s : G) (hs : s ∈ H) :
    s • (d ^ m * x) - d ^ m * x ∈ K := by
  have he : (s • d) ^ 2 - d ^ 2 ∈ K := by
    have h₂ := hK s _ (hd s⁻¹ (H.inv_mem hs) d)
    simp only [smul_mul', smul_sub, smul_inv_smul] at h₂
    rw [show (s • d) ^ 2 - d ^ 2 = (s • d) * (s • d - d) - d * (d - s • d) by ring]
    exact K.sub_mem h₂ (hd s hs d)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, mul_assoc, smul_mul', smul_pow']
  generalize d ^ k * x = y
  simpa only [sub_mul, mul_sub, ← mul_assoc, sq, sub_sub_sub_cancel_right] using
    K.sub_mem (K.mul_mem_right (s • y) he) (K.mul_mem_left d (hd s hs y))

private lemma weighted_cosets {Q : Type} [CommRing Q] [CharP Q p] (u : T →+* Q)
    (H : Subgroup G) [Fintype (G ⧸ H)] (r : (G ⧸ H) → G) (d : T)
    (n : ℕ) (roots : ∀ x : T, ∃ a : Q, a ^ (p ^ n) = u (∑ i, r i • (d * x)))
    (y : G → T) (W : Finset G) (x : T) :
    ∃ a : Q, a ^ (p ^ n) = u (∑ i, cutoff y W (r i) ^ (p ^ n) * (r i • (d * x))) := by
  classical
  induction W using Finset.induction_on generalizing x with
  | empty =>
    simp only [cutoff, prod_empty, one_pow, one_mul]
    exact roots _
  | @insert s W hs ih =>
    obtain ⟨a, ha⟩ := ih ((y s) ^ (p ^ n) * x)
    obtain ⟨b, hb⟩ := ih x
    use a - u (s • y s) * b
    rw [sub_pow_char_pow, ha, mul_pow, hb, map_sum, map_sum, map_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [cutoff, cutoff, prod_insert hs]
    simp only [smul_mul', smul_pow', map_mul, map_pow, map_sub, mul_pow, sub_pow_char_pow]
    ring

variable [Fintype G] [DecidableEq G]

include hK in
theorem coset_power (U : Finset G) (H : Subgroup G) (hH : ∀ s : G, s ∈ H ↔ s ∈ U)
    (y : G → T) (hd : ∀ s ∈ U, ∀ x : T, cutoff y Uᶜ 1 * (x - s • x) ∈ K)
    (n : ℕ) (hn : 0 < n) (v : T) (hv : v ∣ (p : T))
    (roots : ∀ z : T, (∀ s : G, s • z - z ∈ K) → Good (p ^ n) v z) (x : T) :
    Good (p ^ n) v ((cutoff y Uᶜ 1 ^ (p ^ n)) ^ 2 * x) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let e : G ⧸ H := ↑(1 : G)
  let r (u : G ⧸ H) : G := if u = e then 1 else Quotient.out u
  have hr (u : G ⧸ H) : (↑(r u) : G ⧸ H) = u := by
    by_cases hu : u = e
    · subst u; exact congrArg (fun z : G ↦ (↑z : G ⧸ H)) (ite_eq_left rfl)
    exact (congrArg (fun z : G ↦ (↑z : G ⧸ H)) (ite_eq_right hu)).trans (Quotient.out_eq' _)
  let d := cutoff y Uᶜ 1
  let I := Ideal.span {v}
  let u := Ideal.Quotient.mk I
  cases subsingleton_or_nontrivial (T ⧸ I) with
  | inl ht => exact ⟨0, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ht.elim _ _))⟩
  | inr ht =>
    have : CharP (T ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast u]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hv))
    have hf (w : T) : ∃ a : T ⧸ I, a ^ (p ^ n) = u (∑ i, r i • (d ^ (p ^ n) * w)) := by
      have hfixed := fixed_scaled K hK H d (fun s hs ↦ hd s ((hH _).mp hs)) (p ^ n)
        (hp.out.two_le.trans (le_self_pow₀ hp.out.one_lt.le hn.ne')) w
      obtain ⟨a, ha⟩ := roots _ (coset_fixed K hK H r hr _ hfixed)
      exact ⟨u a, by
        rw [← map_pow]; exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm⟩
    obtain ⟨a, ha⟩ := weighted_cosets u H r _ n hf y Uᶜ x
    rw [sum_eq_single e] at ha
    · rw [show r e = 1 from ite_eq_left rfl, one_smul, ← mul_assoc, ← sq] at ha
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow] at ha
      exact ⟨b, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha.symm)⟩
    · intro w _ hw
      have hrw : r w ∉ U := by
        intro h
        exact hw ((hr w).symm.trans (QuotientGroup.eq.mpr
          (by simpa only [mul_one] using H.inv_mem ((hH _).mpr h))))
      rw [cutoff_zero y _ (mem_compl.mpr hrw), zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_mul]
    · exact fun h ↦ (h (mem_univ _)).elim

end ScottishTwenty.Separation.Wild
end
