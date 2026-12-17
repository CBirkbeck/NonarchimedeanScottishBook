module

public import LocalPerfectoid.Questions.Q25.Digits

/-! # One scalar division costs one level of the recursive test -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Digits

open Function

variable {S R : Type} [CommRing S] [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (j : S →+* R) (d : S) (hF : ∀ s : S, ∃ a, d ∣ s - a ^ p) (hd : d ∣ (p : S))
    (hreg : ∀ e : S, e ∣ d → IsLeftRegular (j e))
    (hpow : ∀ e : S, e ∣ d → ∀ a, (j e) ^ p ∣ a ^ p → j e ∣ a)

include hF hd hreg hpow in
/-- The normalized error at the previous depth absorbs division by any
scalar factor of d having enough successive p-th roots. -/
theorem divide_step (n : ℕ) (t : S) (ht : t ^ (p ^ (n + 1)) ∣ d) (x : R)
    (hx : Digits p (j d) (n + 1) (j (t ^ (p ^ (n + 1))) * x)) :
    Digits p (j d) n x := by
  induction n generalizing t x with
  | zero => trivial
  | succ n ih =>
    let e := t ^ (p ^ (n + 1))
    have he : t ^ (p ^ (n + 1 + 1)) = e ^ p := by rw [pow_succ, pow_mul]
    rw [he] at ht hx
    obtain ⟨a, b, ha, hb, h⟩ := hx
    have hed : e ∣ d := (dvd_pow_self _ hp.out.ne_zero).trans ht
    have hda : (j e) ^ p ∣ a ^ p := by
      rw [← map_pow, show a ^ p = j (e ^ p) * x - j d * b by rw [h, add_sub_cancel_right]]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (map_dvd j ht) _)
    obtain ⟨c, rfl⟩ := hpow e hed a hda
    have hc : Digits p (j d) n c := ih t hed c ha
    obtain ⟨z, hz⟩ := ht
    have hxe : x = c ^ p + j z * b := by
      apply hreg (e ^ p) ⟨z, hz⟩
      dsimp only
      rw [mul_add, ← mul_assoc (j (e ^ p)) (j z), ← map_mul, ← hz]
      rw [map_pow] at h ⊢
      rwa [mul_pow] at h
    obtain ⟨T, hT⟩ := ring p j d hF hd (n + 1)
    have hc' : c ^ p ∈ T := (hT _).mpr
      ⟨c, 0, hc, multiple p (j d) n 0 (dvd_zero _), by simp⟩
    rw [hxe, ← hT]
    exact T.add_mem hc' (T.mul_mem ((hT _).mpr (constant p j d hF _ z)) ((hT _).mpr hb))

include hF hd hreg hpow in
/-- One level remains after N successive divisions. -/
theorem divide (N : ℕ) (t : S) (ht : t ^ (p ^ (N + 1)) = d) (x : R)
    (hx : Digits p (j d) (N + 1) ((j d) ^ N * x)) : ∃ y, j d ∣ x - y ^ p := by
  induction N generalizing t with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact (one p _ _).mp hx
  | succ N ih =>
    apply ih (t ^ p) (by rw [← pow_mul, ← pow_succ']; exact ht)
    apply divide_step p j d hF hd hreg hpow (N + 1) t (dvd_of_eq ht)
    rwa [ht, ← mul_assoc, ← pow_succ']

variable {T I : Type} [CommRing T] [Fintype I] (s : S →+* T) (q : T →+* R)
    (σ : R →+* R) (hs : ∀ a, q (s a) = j a) (hσ : ∀ a, σ (j a) = j a)
    (v : I → T)

omit [Fintype I] in
include hs hσ hF hd in
theorem generate (N : ℕ) (m : ℕ)
    (hg : Subring.closure (Set.range s ∪ Set.range v ∪ {x | s (d ^ N) ∣ x}) = ⊤)
    (hv : ∀ i, Digits p (j d) N ((σ ^ m) (q (v i)))) (x : T) :
    Digits p (j d) N ((σ ^ m) (q x)) := by
  obtain ⟨U, hU⟩ := ring p j d hF hd N
  have hf (a : S) : (σ ^ m) (q (s a)) = j a := by
    rw [hs, RingHom.coe_pow, iterate_fixed (hσ a)]
  have htop : ⊤ ≤ U.comap ((σ ^ m).comp q) := by
    rw [← hg, Subring.closure_le]
    intro y hy
    change (σ ^ m) (q y) ∈ U
    rw [hU]
    rcases hy with ((⟨a, rfl⟩ | ⟨i, rfl⟩) | hy)
    · rw [hf]
      exact constant p j d hF N a
    · exact hv i
    · have h := map_dvd (σ ^ m) (map_dvd q (show s (d ^ N) ∣ y from hy))
      rw [hf, map_pow] at h
      exact multiple p _ _ _ h
  exact (hU _).mp (htop (Subring.mem_top x))

omit [Fintype I] in
include hs hσ hF hd hreg hpow in
/-- A bounded denominator for representatives, up to an error of one
more scalar power, is sufficient for a finite coordinate test at the same iterate. -/
theorem fixed (N : ℕ) (t : S) (ht : t ^ (p ^ (N + 1)) = d)
    (hg : Subring.closure (Set.range s ∪ Set.range v ∪ {x | s (d ^ (N + 1)) ∣ x}) = ⊤)
    (hb : ∀ x, ∃ y, (j d) ^ (N + 1) ∣ (j d) ^ N * x - q y) :
    ∀ m : ℕ, (∀ i, Digits p (j d) (N + 1) ((σ ^ m) (q (v i)))) →
      ∀ x, ∃ y, j d ∣ (σ ^ m) x - y ^ p := by
  intro m hm x
  obtain ⟨y, hy⟩ := hb x
  have h := map_dvd (σ ^ m) hy
  rw [map_pow, map_sub, map_mul, map_pow, show (σ ^ m) (j d) = j d by
    rw [RingHom.coe_pow, iterate_fixed (hσ d)]] at h
  obtain ⟨U, hU⟩ := ring p j d hF hd (N + 1)
  have hu := (hU _).mpr (multiple p _ _ _ h)
  have hv := (hU _).mpr (generate p j d hF hd s q σ hs hσ v (N + 1) m hg hm y)
  have ha := U.add_mem hu hv
  rw [sub_add_cancel] at ha
  exact divide p j d hF hd hreg hpow N t ht _ ((hU _).mp ha)

include hs hσ hF hd hreg hpow in
/-- A bounded denominator for representatives, up to an error of one
more scalar power, is sufficient for a finite coordinate test. -/
theorem finite_test (N : ℕ) (t : S) (ht : t ^ (p ^ (N + 1)) = d)
    (hg : Subring.closure (Set.range s ∪ Set.range v ∪ {x | s (d ^ (N + 1)) ∣ x}) = ⊤)
    (hb : ∀ x, ∃ y, (j d) ^ (N + 1) ∣ (j d) ^ N * x - q y) :
    (∀ x, ∃ m : ℕ, ∃ y, j d ∣ (σ ^ m) x - y ^ p) ↔
      ∃ m : ℕ, ∀ i, Digits p (j d) (N + 1) ((σ ^ m) (q (v i))) := by
  constructor
  · intro H
    exact simultaneous p (j d) σ (hσ d) (fun i ↦ q (v i)) H _
  · rintro ⟨m, hm⟩ x
    exact ⟨m, fixed p j d hF hd hreg hpow s q σ hs hσ v N t ht hg hb m hm x⟩

end ScottishTwentyFive.Eventual.Digits
end
