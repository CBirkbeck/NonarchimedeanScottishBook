module
public import LocalPerfectoid.Questions.Q20.TameTrace
public import LocalPerfectoid.Questions.Q20.TamePrecision

/-! # Passing a uniform bound for powers of the Frobenius error through the trace -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti.Perfectoid Kummer Fourier.Deep Finset

variable {p m : ℕ} [hp : Fact p.Prime] {T R : Type} [CommRing T] [CommRing R] [Algebra T R]

theorem sum_error {N : ℕ} (x y : Fin m → R) (h : ∀ i, (p : R) ∣ (x i - y i ^ p) ^ N) :
    (p : R) ∣ ((∑ i, x i) - (∑ i, y i) ^ p) ^ (p ^ N) := by
  let I := Ideal.span {(p : R)}
  let f := Ideal.Quotient.mk I
  have he (a : R) : (p : R) ∣ a ↔ f a = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [he]
  cases subsingleton_or_nontrivial (R ⧸ I) with
  | inl h' => exact h'.elim _ _
  | inr h' =>
    have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast f]; exact (he _).mp dvd_rfl)
    let F := iterateFrobenius (R ⧸ I) p N
    rw [map_pow]
    change F (f _) = 0
    rw [map_sub, map_sub, map_sum f, map_pow f, map_sum f, sub_eq_zero]
    change F _ = F (frobenius (R ⧸ I) p _)
    rw [map_sum (frobenius _ p), map_sum, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h' := (he _).mp ((h i).trans (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt (n := N)).le))
    rw [map_pow] at h'
    change F (f _) = 0 at h'
    rw [map_sub, map_sub, map_pow, sub_eq_zero] at h'
    exact h'

variable (z : R) (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)
local notation "L" => lattice (m := m) T z

include hz in
theorem trace_error [Algebra.IsIntegral T R] [IsReduced R]
    (hi : Function.Injective (algebraMap T R)) (hs : SwanSeminormal T)
    (hr : ∀ a : T, (p : R) ∣ algebraMap T R a → (p : T) ∣ a)
    (a b : T) (x y : L) (hx : (∑ i, x.val i) = algebraMap T R b) {N : ℕ}
    (hy : (p : L) ∣ (algebraMap T (L) a * x - y ^ p) ^ N) :
    ∃ c : T, (p : T) ∣ (a * b - c ^ p) ^ (p ^ N) := by
  obtain ⟨c, hc⟩ := sum_lattice z hz hi hs y
  refine ⟨c, hr _ ?_⟩
  rw [map_pow, map_sub, map_pow, map_mul, hc, ← hx, mul_sum]
  refine sum_error (fun i ↦ algebraMap T R a * x.val i) y.val ?_
  intro i
  let e := (Pi.evalRingHom (fun _ : Fin m ↦ R) i).comp (L).val.toRingHom
  have h := map_dvd e hy
  rw [map_natCast, map_pow, map_sub, map_pow, map_mul] at h
  exact h

variable {S W : Type} [CommRing S] [CommRing W]

def extend (D : Data p S) (j : S →+* W) [IsIntegralPerfectoid p W] : Data p W where
  t n := j (D.t n)
  e := Units.map j.toMonoidHom D.e
  base := by rw [← map_natCast j, D.base, map_mul]; rfl
  roots n := by rw [← map_pow, D.roots]
  surj := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow

end ScottishTwenty.Tame
end
