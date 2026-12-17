module

public import LocalPerfectoid.Questions.Q20.ScalarContent
public import LocalPerfectoid.Questions.Q20.Residues

/-! # Vertical principal descent over a perfectoid Tate base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer Separation.Wild

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "J" => Ideal.radical (Ideal.span {(p : A)})
local notation "r" => Ideal.Quotient.mk (J)

/-- Scale by an entire pⁿ-th power before applying radical approximation
in A°. Dividing by the scaling unit gives the assertion in A. -/
lemma tate_deep (d : A) (n : ℕ) :
    ∃ h : A, h ∈ (Ideal.span {d}).radical ∧ (r h) ^ (p ^ n) = r d := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hπ.isTopologicallyNilpotent.pow (pow_ne_zero n hp.out.ne_zero))
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem) d
  rw [pow_right_comm] at hm
  let u := (hπ.isUnit.pow m).unit
  let d' : S := ⟨d * u.val ^ (p ^ n), hm⟩
  obtain ⟨h, hh, he⟩ := deep (p := p) d' n
  have hh' : (h : A) ∈ (Ideal.span {d}).radical := by
    obtain ⟨k, hk⟩ := hh
    have hd := map_dvd (S).subtype (Ideal.mem_span_singleton.mp hk)
    rw [map_pow] at hd
    exact ⟨k, Ideal.mem_span_singleton.mpr ((dvd_mul_right d _).trans hd)⟩
  have he' : (r (h : A)) ^ (p ^ n) = r d' := by
    rw [← map_pow]
    apply Ideal.Quotient.eq.mpr
    rw [← map_pow] at he
    obtain ⟨k, hk⟩ := Ideal.Quotient.eq.mp he
    have hd := map_dvd (S).subtype (Ideal.mem_span_singleton.mp hk)
    rw [map_natCast, map_pow, map_sub, map_pow] at hd
    exact ⟨k, Ideal.mem_span_singleton.mpr hd⟩
  refine ⟨h.val * (u⁻¹).val, (Ideal.span {d}).radical.mul_mem_right _ hh', ?_⟩
  rw [map_mul, mul_pow, he']
  change r (d * u.val ^ (p ^ n)) * _ = _
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow, mul_one]

variable [CommRing B] [Algebra A B]

local notation "j" => algebraMap A B

lemma divide_tate (hs : SwanSeminormal B) (q : Ideal A) [hq : q.IsPrime]
    (hpq : (p : A) ∈ q) {x : B} {n : ℕ} (hn : 0 < n) (hx : (p : B) ∣ x ^ n) :
    ∃ t ∈ q, ∃ y : B, j t * y = x := by
  have : IsReduced B := reduced_of_swan hs
  obtain ⟨E⟩ := data_of_integral p (S)
  let D := ofData E
  have h₀ : (D.t 0 : A) ∈ q := by
    have he := map_dvd (S).subtype (E.dvd_t 0)
    rw [map_natCast, map_pow, pow_zero, pow_one] at he
    exact q.mem_of_dvd he hpq
  have he := D.shift 0 (n + 1)
  rw [Nat.zero_add] at he
  have he' : (D.t (n + 1) : A) ^ (p ^ (n + 1)) = (D.t 0 : A) :=
    (map_pow (S).subtype _ _).symm.trans (congrArg (S).subtype he)
  have hd := map_dvd (S).subtype (he.symm ▸ D.dvd : D.t (n + 1) ^ (p ^ (n + 1)) ∣ (p : S))
  rw [map_pow, map_natCast] at hd
  have hu := map_dvd j hd
  rw [map_pow, map_natCast] at hu
  have hw : j (D.t (n + 1) : A) ^ (n + 1) ∣ x ^ n :=
    (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans (hu.trans hx)
  obtain ⟨c, hc⟩ := hw
  obtain ⟨y, hy, _⟩ := hs.divide hn hc
  exact ⟨_, hq.mem_of_pow_mem _ (he'.symm ▸ h₀), y, hy⟩

/-- Over any perfectoid Tate base, scalar functionals send the radical of
a principal extended ideal into every prime containing p and its generator.
There is no integrality, flatness or continuity assumption on the algebra. -/
theorem vertical_tate (hs : SwanSeminormal B) (q : Ideal A) [hq : q.IsPrime]
    (hpq : (p : A) ∈ q) (l : B →ₗ[A] A) (d : A) (hd : d ∈ q) (v : B)
    (hv : v ∈ (Ideal.span {j d}).radical) : l v ∈ q := by
  by_contra hl
  have : IsReduced B := reduced_of_swan hs
  obtain ⟨m, hm⟩ := hv
  let n := m + 1
  have hn : j d ∣ v ^ n :=
    (Ideal.mem_span_singleton.mp hm).trans (pow_dvd_pow _ (Nat.le_succ m))
  obtain ⟨h, hh, he⟩ := tate_deep (p := p) d (2 * n)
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
  have hpow : (p : B) ∣ (j u * v) ^ (n * k + 1) := by
    rw [pow_succ, pow_mul]
    exact dvd_mul_of_dvd_left (hp'.trans (pow_dvd_pow_of_dvd hv' k)) _
  obtain ⟨t, ht, y, hy⟩ := divide_tate hs q hpq (Nat.succ_pos _) hpow
  have hwl := congrArg l hy
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hwl
  have huq : u * l v ∈ q := hwl ▸ q.mul_mem_right (l y) ht
  exact (hq.mem_or_mem huq).elim hu hl

end ScottishTwenty.Content
end
