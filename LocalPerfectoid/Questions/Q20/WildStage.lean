module
public import LocalPerfectoid.Questions.Q20.DiffAction
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Conductors at variable precision -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation.Wild
open Function Finset TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {T S G : Type} [CommRing T] [CommRing S]
    [Group G] [MulSemiringAction G T] [Algebra S T]
local notation "j" => algebraMap S T

theorem divides (D : Data p S) (e : ℕ) : j (D.t e) ∣ (p:T) := by
  rw [← map_natCast j]
  exact map_dvd j ((dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (D.t_dvd e))

def stage (D : Data p S) (T : Type) [CommRing T] [Algebra S T] (e n : ℕ) : Ideal T where
  carrier := {d | ∀ x : T, Good (p^n) (algebraMap S T (D.t e)) (d*x)}
  zero_mem' := fun x ↦ ⟨0,by rw [zero_mul,zero_pow (pow_ne_zero n hp.out.ne_zero),sub_self];exact dvd_zero _⟩
  add_mem' := fun {a b} ha hb x ↦ by
    obtain ⟨y,hy⟩ := ha x
    obtain ⟨z,hz⟩ := hb x
    obtain ⟨w,hw⟩ := exists_add_pow_prime_pow_eq hp.out y z n
    refine ⟨y+z,?_⟩
    rw [add_mul,hw,show a*x+b*x-(y^(p^n)+z^(p^n)+(p:T)*y*z*w) =
        (a*x-y^(p^n))+(b*x-z^(p^n))-(p:T)*(y*z*w) by ring]
    exact dvd_sub (dvd_add hy hz) (dvd_mul_of_dvd_left (divides D e) _)
  smul_mem' := fun c d hd x ↦ by rw [smul_eq_mul,mul_comm c,mul_assoc];exact hd _

lemma p_mem (D : Data p S) (e n : ℕ) : (p:T) ∈ stage D T e n := by
  intro x
  refine ⟨0,?_⟩
  rw [zero_pow (pow_ne_zero n hp.out.ne_zero),sub_zero]
  exact dvd_mul_of_dvd_left (divides D e) _

lemma stage_le (D : Data p S) (n : ℕ) {e b : ℕ} (h : e ≤ b) :
    stage D T e n ≤ stage D T b n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro d hd x
  obtain ⟨y,hy⟩ := hd x
  have hv : j (D.t (e+k)) ∣ j (D.t e) := by
    rw [← Fourier.Deep.shift_pow D e k,map_pow]
    exact dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)
  exact ⟨y,hv.trans hy⟩

lemma stage_smul [SMulCommClass G S T] (D : Data p S) (e n : ℕ)
    (s : G) {x : T} (hx : x ∈ stage D T e n) : s • x ∈ stage D T e n := by
  intro a
  obtain ⟨y,hy⟩ := hx (s⁻¹ • a)
  have h := map_dvd (MulSemiringAction.toAlgHom S T s) hy
  rw [AlgHom.commutes,map_sub,map_pow,map_mul] at h
  change j (D.t e) ∣ (s • x) * (s • s⁻¹ • a) - (s • y) ^ (p^n) at h
  rw [smul_inv_smul] at h
  exact ⟨_,h⟩

/-- Iteration of p-power generation for arbitrary precision ideals. -/
theorem prod_iter (h : Saturated p G T) (W : Finset G) (n : ℕ) (K : Ideal T)
    (hK : (p:T) ∈ K) (hW : ∀ y : G → T, ((cutoff y W 1)^(p^n))^2 ∈ K) :
    (∏ s ∈ W, differences T s) ≤ K := by
  induction n generalizing K with
  | zero =>
    apply Separation.prod_le h hK
    intro y
    rw [← cutoff_one]
    apply K.mem_of_dvd _ (hW y)
    rw [pow_zero,pow_one]
    exact pow_dvd_pow_of_dvd (dvd_pow_self _ hp.out.ne_zero) _
  | succ n ih =>
    cases subsingleton_or_nontrivial (T ⧸ K) with
    | inl hc =>
      intro x _
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hc.elim _ _)
    | inr hc =>
      let r := Ideal.Quotient.mk K
      have hz : (p:T ⧸ K) = 0 := by rw [← map_natCast r];exact Ideal.Quotient.eq_zero_iff_mem.mpr hK
      have : CharP (T ⧸ K) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
      let L := RingHom.ker ((frobenius (T ⧸ K) p).comp r)
      have hL (x : T) : x ∈ L ↔ x^p ∈ K := by
        rw [RingHom.mem_ker,RingHom.comp_apply,frobenius_def,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
      have hi : (∏ s ∈ W, differences T s) ≤ L := by
        apply ih L ((hL _).mpr (K.mem_of_dvd (dvd_pow_self _ hp.out.ne_zero) hK))
        intro y
        rw [hL,pow_right_comm,← pow_mul (cutoff y W 1) (p^n) p,← pow_succ]
        exact hW y
      apply Separation.prod_le h hK
      intro y
      rw [← cutoff_one,sq]
      exact K.mul_mem_left _ ((hL _).mp (hi (cutoff_mem y W)))

end ScottishTwenty.Separation.Wild
end
