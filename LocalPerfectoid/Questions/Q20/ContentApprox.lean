module
public import LocalPerfectoid.Questions.Q20.ContentExpansion

/-! # Full principal descent away from p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S T : Type} [CommRing S] [IsIntegralPerfectoid p S]
    [CommRing T] [Algebra S T] {n r : ℕ} {d : S} {v : T}
    (hs : SwanSeminormal T) (hn : 0 < n) (hv : algebraMap S T d ∣ v^n)
    (l : T →ₗ[S] S) (D : Data p S)

include hs hn hv D in
lemma coefficient_approx (hr : 2*n ≤ r+1) (s : ℕ) (he : p^s = r+1)
    (m : ℕ) : ∃ y : S, (p:S)^m ∣ (p:S) * (l v)^2 - y ∧ d ∣ y^(2*(r+1)) := by
  have : IsReduced T := reduced_of_swan hs
  let i := (r+1)*m
  let M := i+1
  let k := s+(r+1)*M
  have hk : 0 < k := by unfold k M;positivity
  have hL : r+1 ∣ p^k := by rw [← he];exact pow_dvd_pow _ (Nat.le_add_right _ _)
  have hM : (r+1)*M ≤ p^k := (Nat.le_add_left _ _).trans (Nat.lt_pow_self hp.out.one_lt).le
  have hα : D.t s^(r+1) ∣ (p:S) := he ▸ D.t_dvd s
  obtain ⟨Y,R,hY,hY',hR,hα'⟩ := expansion hs hn hv l D hr _ hα i k hk hL hM i (Nat.lt_succ_self i)
  have hd : (p:S)^m ∣ D.t s^i := by
    have h : (p:S) ∣ D.t s^(r+1) := he ▸ D.dvd_t s
    rw [show i=(r+1)*m from rfl,pow_mul]
    exact pow_dvd_pow_of_dvd h _
  obtain ⟨u,hu⟩ := (pow_dvd_pow_of_dvd hd (r+1)).trans hα'
  have hcut := hR.relax (show r*M ≤ (r+1)*M-1-i by rw [add_mul,one_mul];unfold M;omega)
  let a := (p:S)^m
  have hrat : R^r ∣ (a^r*u)^(r+1) := by
    rw [hu,mul_pow,mul_pow,pow_right_comm a r]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (Nat.le_succ _))
  obtain ⟨b,hb⟩ := coefficient_divide hs hn hv l (Nat.succ_pos i) hr hcut hrat
  have hR' : R*l v = d*(a*b) := by
    change R = a^(r+1)*u at hu
    rw [hu,pow_succ']
    calc
      _ = a * ((a^r*u)*l v) := by ring
      _ = _ := by rw [hb];ring
  have hc : d*(D.t i^i*l v) = d*(Y+a*b) := by
    rw [mul_add,← hR',← hY];ring
  have hz := clear_support hn hv l hc
  obtain ⟨c,hec⟩ := (pow_dvd_pow (D.t i) (Nat.lt_pow_self hp.out.one_lt).le).trans (D.t_dvd i)
  refine ⟨Y*(c*l v),?_,?_⟩
  · refine ⟨c*l v*b,?_⟩
    calc
      _ = c*(l v*(D.t i^i*l v))-Y*(c*l v) := by rw [hec];ring
      _ = _ := by rw [hz];unfold a;ring
  rw [mul_pow]
  exact (divide_image hs l hY').trans (mul_dvd_mul (dvd_refl _) ((dvd_mul_left _ _).trans
    (dvd_pow_self _ (by positivity))))

end ScottishTwenty.Content
end
