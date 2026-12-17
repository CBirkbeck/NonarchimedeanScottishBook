module
public import LocalPerfectoid.Questions.Q20.ContentExpansion

/-! # Full principal descent away from p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
    {r : ℕ} {d z : S} (D : Data p S)

omit hp [IsIntegralPerfectoid p S] in
lemma DividesAt.image (H : DividesAt d z r) {x : S} {b : ℕ} (h : OrderCut d 1 b x) :
    d ∣ x ^ b * z := by
  apply H (M := 1) (x := x ^ b) (by decide) _ (pow_dvd_pow _ (Nat.le_succ _))
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, ?_⟩
  rw [one_mul, pow_mul] at h
  apply (pow_dvd_pow _ (show r * 1 * m + 1 ≤ (m + 1) * (r + 1) by nlinarith)).trans
  rw [pow_mul, mul_one, mul_comm (r + 1), pow_mul (x ^ b)]
  exact pow_dvd_pow_of_dvd h _

include D in
lemma approximate (H : DividesAt d z r) (hcanc : ∀ a b : S, d * a = d * b → z * a = z * b)
    (hr : 0 < r) (s : ℕ) (he : p ^ s = r + 1)
    (m : ℕ) : ∃ y : S, (p : S) ^ m ∣ (p : S) * (z) ^ 2 - y ∧ d ∣ y ^ (2 * (r + 1)) := by
  let i := (r + 1) * m
  let M := i + 1
  let k := s + (r + 1) * M
  have hk : 0 < k := by unfold k M; positivity
  have hL : r + 1 ∣ p ^ k := by rw [← he]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  have hM : (r + 1) * M ≤ p ^ k := (Nat.le_add_left _ _).trans (Nat.lt_pow_self hp.out.one_lt).le
  have hα : D.t s ^ (r + 1) ∣ (p : S) := he ▸ D.t_dvd s
  obtain ⟨Y, R, hY, hY', hR, hα'⟩ := expansion D H hr _ hα i k hk hL hM i (Nat.lt_succ_self i)
  have hd : (p : S) ^ m ∣ D.t s ^ i := by
    have h : (p : S) ∣ D.t s ^ (r + 1) := he ▸ D.dvd_t s
    rw [show i = (r + 1) * m from rfl, pow_mul]
    exact pow_dvd_pow_of_dvd h _
  obtain ⟨u, hu⟩ := (pow_dvd_pow_of_dvd hd (r + 1)).trans hα'
  have hcut := hR.relax (show r * M ≤ (r + 1) * M - 1 - i by rw [add_mul, one_mul]; unfold M; omega)
  let a := (p : S) ^ m
  have hrat : R ^ r ∣ (a ^ r * u) ^ (r + 1) := by
    rw [hu, mul_pow, mul_pow, pow_right_comm a r]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (Nat.le_succ _))
  obtain ⟨b, hb⟩ := H (Nat.succ_pos i) hcut hrat
  have hR' : R * z = d * (a * b) := by
    change R = a ^ (r + 1) * u at hu
    rw [hu, pow_succ']
    calc
      _ = a * ((a ^ r * u) * z) := by ring
      _ = _ := by rw [hb]; ring
  have hc : d * (D.t i ^ i * z) = d * (Y + a * b) := by
    rw [mul_add, ← hR', ← hY]; ring
  have hz := hcanc _ _ hc
  obtain ⟨c, hec⟩ := (pow_dvd_pow (D.t i) (Nat.lt_pow_self hp.out.one_lt).le).trans (D.t_dvd i)
  refine ⟨Y * (c * z), ?_, ?_⟩
  · refine ⟨c * z * b, ?_⟩
    calc
      _ = c * (z * (D.t i ^ i * z)) - Y * (c * z) := by rw [hec]; ring
      _ = _ := by rw [hz]; unfold a; ring
  rw [mul_pow]
  exact (H.image hY').trans (mul_dvd_mul (dvd_refl _) ((dvd_mul_left _ _).trans
    (dvd_pow_self _ (by positivity))))

section
variable {T : Type}
    [CommRing T] [Algebra S T] {n : ℕ} {v : T}
    (hs : SwanSeminormal T) (hn : 0 < n) (hv : algebraMap S T d ∣ v ^ n)
    (l : T →ₗ[S] S)

include hs hn hv in
lemma coefficient_approx (D : Data p S) (hr : 2 * n ≤ r + 1) (s : ℕ) (he : p ^ s = r + 1)
    (m : ℕ) : ∃ y : S, (p : S) ^ m ∣ (p : S) * (l v) ^ 2 - y ∧ d ∣ y ^ (2 * (r + 1)) := by
  have : IsReduced T := reduced_of_swan hs
  refine approximate (d := d) (z := l v) D (r := r) ?_ (fun _ _ h ↦ clear_support hn hv l h)
    (by omega) s he m
  intro M x y hM hx hy
  exact coefficient_divide hs hn hv l hM hr hx hy
end

end ScottishTwenty.Content
end
