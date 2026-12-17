module
public import LocalPerfectoid.Questions.Q20.SwanContent
public import LocalPerfectoid.Questions.Q20.WildStage
public import LocalPerfectoid.Questions.Q20.TamePrecision

/-! # A principal radical test for linear maps from a Swan lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer Separation.Wild

variable {S T B : Type} [CommRing S] [CommRing T] [Algebra S T] {p : ℕ}
    [hp : Fact p.Prime] [IsIntegralPerfectoid p S]
local notation "J" => Ideal.radical (Ideal.span {(p : S)})
local notation "r" => Ideal.Quotient.mk (J)
local notation "j" => algebraMap S T

lemma deep (d : S) (n : ℕ) :
    ∃ h : S, h ∈ (Ideal.span {d}).radical ∧ (r h) ^ (p ^ n) = r d := by
  induction n with
  | zero => exact ⟨d, Ideal.le_radical (Ideal.mem_span_singleton_self _), by simp⟩
  | succ n ih =>
    obtain ⟨h, hh, h₁⟩ := ih
    obtain ⟨D⟩ := data_of_integral p S
    obtain ⟨x, z, hz⟩ := D.surj h
    have hx : x ^ p + p * z = h := by rw [← hz, add_sub_cancel]
    obtain ⟨u, hu, he⟩ := Fourier.uniform_approximation p x z
    have hu' : r u = r x := Ideal.Quotient.eq.mpr ⟨_, Ideal.mem_span_singleton.mpr he⟩
    have hx' : r h = r (x ^ p) :=
      Ideal.Quotient.eq.mpr (Ideal.le_radical (Ideal.mem_span_singleton.mpr ⟨z, hz⟩))
    rw [hx] at hu
    exact ⟨u, Ideal.mem_radical_of_pow_mem ((Ideal.span {d}).radical.mem_of_dvd hu hh),
      by rw [pow_succ', pow_mul, hu', ← map_pow, ← hx', h₁]⟩

omit [IsIntegralPerfectoid p S] in
private lemma divide_scale (D : Scale p S) (hs : SwanSeminormal T)
    {x : T} {n : ℕ} (hn : 0 < n) (hx : (p : T) ∣ x ^ n) :
    ∃ y : T, j (D.t (n + 1)) * y = x := by
  have : IsReduced T := reduced_of_swan hs
  have he := D.shift 0 (n + 1)
  rw [Nat.zero_add] at he
  have hu := map_dvd j (he.symm ▸ D.dvd : D.t (n + 1) ^ (p ^ (n + 1)) ∣ (p : S))
  rw [map_pow, map_natCast] at hu
  have hw : j (D.t (n + 1)) ^ (n + 1) ∣ x ^ n :=
    (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans (hu.trans hx)
  obtain ⟨c, hc⟩ := hw
  obtain ⟨y, hy, _⟩ := hs.divide hn hc
  exact ⟨y, hy⟩

/-- The compatible roots in the scale and Swan division suffice even when the
parameter is a zero divisor. -/
theorem vertical_at (D : Scale p S) (hs : SwanSeminormal T) (q : Ideal S) [hq : q.IsPrime]
    (hpq : D.t 0 ∈ q)
    (l : T →ₗ[S] S) (d : S) (hd : d ∈ q) (v : T)
    (hv : v ∈ (Ideal.span {j d}).radical) : l v ∈ q := by
  by_contra hl
  have : IsReduced T := reduced_of_swan hs
  obtain ⟨m, hm⟩ := hv
  let n := m + 1
  have hn : j d ∣ v ^ n := by
    rw [show n = m + 1 from rfl, pow_succ]
    exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hm) _
  obtain ⟨h, hh, he⟩ := deep (p := p) d (2 * n)
  obtain ⟨s, hs', hsd⟩ := bounded hs (Nat.succ_pos _) hn q l hl hh
  have hh' : d ^ 2 ∣ s ^ 2 * h ^ (p ^ (2 * n)) := by
    apply (pow_dvd_pow_of_dvd hsd 2).trans
    rw [mul_pow, ← pow_mul]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by
      rw [mul_comm n 2]; exact (Nat.lt_pow_self hp.out.one_lt).le))
  obtain ⟨c, hc⟩ := hh'
  let u := s ^ 2 - d * c
  have hu : u ∉ q := by
    intro hu
    have hq' : s ^ 2 ∈ q := by
      simpa only [u, sub_add_cancel] using q.add_mem hu (q.mul_mem_right c hd)
    exact hs' (hq.mem_of_pow_mem 2 hq')
  have hud : u * d ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [show u * d = s ^ 2 * d - s ^ 2 * h ^ (p ^ (2 * n)) by rw [hc]; unfold u; ring]
    rw [map_sub, map_mul, map_mul, map_pow _ h, he, sub_self]
  obtain ⟨k, hk⟩ := hud
  have hv' : j (u * d) ∣ (j u * v) ^ n := by
    rw [map_mul, mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero _)) hn
  have hp' := map_dvd j (Ideal.mem_span_singleton.mp hk)
  rw [map_pow, map_natCast] at hp'
  have hpow : (p : T) ∣ (j u * v) ^ (n * k + 1) := by
    rw [pow_succ, pow_mul]
    exact dvd_mul_of_dvd_left (hp'.trans (pow_dvd_pow_of_dvd hv' k)) _
  obtain ⟨y, hy⟩ := divide_scale D hs (Nat.succ_pos _) hpow
  have hwl := congrArg l hy
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hwl
  have he := D.shift 0 (n * k + 1 + 1)
  rw [Nat.zero_add] at he
  have hwq : D.t (n * k + 1 + 1) ∈ q := hq.mem_of_pow_mem (p ^ (n * k + 1 + 1)) (by rwa [he])
  have huq : u * l v ∈ q := hwl ▸ q.mul_mem_right (l y) hwq
  exact (hq.mem_or_mem huq).elim hu hl

/-- At a prime over `p` every linear functional sends the radical of a principal
extended ideal into the given prime. -/
theorem vertical (hs : SwanSeminormal T)
    (q : Ideal S) [hq : q.IsPrime] (hpq : (p : S) ∈ q) (l : T →ₗ[S] S)
    (d : S) (hd : d ∈ q) (v : T) (hv : v ∈ (Ideal.span {j d}).radical) : l v ∈ q := by
  obtain ⟨E⟩ := data_of_integral p S
  apply vertical_at (ofData E) hs q _ l d hd v hv
  exact hq.mem_of_pow_mem (p ^ 0) (q.mem_of_dvd (E.dvd_t 0) hpq)

/-- Compatibility with the version stated using an ambient algebra. -/
theorem principal_at [CommRing B] [Algebra T B]
    (D : Scale p S) (_hB : IsUnit (algebraMap T B (algebraMap S T (D.t 0))))
    (hs : SwanSeminormal T) (q : Ideal S) [hq : q.IsPrime] (hpq : D.t 0 ∈ q)
    (l : T →ₗ[S] S) (d : S) (hd : d ∈ q) (v : T)
    (hv : v ∈ (Ideal.span {j d}).radical) : l v ∈ q :=
  vertical_at D hs q hpq l d hd v hv

theorem principal [CommRing B] [Algebra T B]
    (_hu : IsUnit (p : B)) (hs : SwanSeminormal T)
    (q : Ideal S) [hq : q.IsPrime] (hpq : (p : S) ∈ q) (l : T →ₗ[S] S)
    (d : S) (hd : d ∈ q) (v : T) (hv : v ∈ (Ideal.span {j d}).radical) : l v ∈ q :=
  vertical hs q hpq l d hd v hv

end ScottishTwenty.Content
end
