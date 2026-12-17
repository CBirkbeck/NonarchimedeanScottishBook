module
public import LocalPerfectoid.Questions.Q20.LaurentOpen
import Mathlib.Tactic.Ring

/-! # Splitting Laurent polynomials in the two integral lattices -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti.Huber ScottishNine.Laurent Polynomial Topology Filter
variable {B C E : Type} [CommRing B] [CommRing C] [CommRing E]
    [TopologicalSpace B] [IsTopologicalRing B] [TopologicalSpace C] [IsTopologicalRing C]
    [IsTateRing B] [IsTateRing C]
    (s : B →+* E) (t : C →+* E)

def image : AddSubgroup E :=
  ((powerBoundedSubring B).map s).toAddSubgroup ⊔ ((powerBoundedSubring C).map t).toAddSubgroup

theorem image_mem {e : E} : e ∈ image s t ↔
    ∃ b c, IsPowerBounded b ∧ IsPowerBounded c ∧ s b - t c = e := by
  rw [image, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨b, -c, mem_powerBoundedSubring.mp hb, (mem_powerBoundedSubring.mp hc).neg, by simp⟩
  · rintro ⟨b, c, hb, hc, rfl⟩
    exact ⟨_, ⟨b, mem_powerBoundedSubring.mpr hb, rfl⟩, _, ⟨-c, mem_powerBoundedSubring.mpr hc.neg,
      rfl⟩,
      by simp [sub_eq_add_neg]⟩

variable {A S : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing S] [Algebra A S] (l : A →+* B) (r : A →+* C)
    (hl : Continuous l) (hr : Continuous r) (comm : ∀ a, s (l a) = t (r a))
    (u : A) (hu : IsPowerBounded (l u)) (v : C) (hv : r u * v = 1) (hb : IsPowerBounded v)
    (k : S →+* E) (hk : ∀ a, k (algebraMap A S a) = s (l a))
local notation "O" => powerBoundedSubring A
local notation "j" => RingHom.comp (algebraMap A S) (Subring.subtype (powerBoundedSubring A))

include hl hr comm hu hv hb hk in
theorem polynomial {p : ℕ} [hp : Fact p.Prime] (f g : ℕ → O) (h₀ : IsUnit (f 0 : A))
    (he : u * (f 0 : A) = g 0) (hf : ∀ n, f (n + 1) ^ p = f n) (hg : ∀ n, g (n + 1) ^ p = g n)
    (x : ℕ → S) (hx : ∀ n, algebraMap A S (g n : A) * x n = algebraMap A S (f n : A))
    {z : S} (hz : z ∈ polys j x) : k z ∈ image s t := by
  obtain ⟨n, m, e, h⟩ := Eventually.exists (show ∀ᶠ n in atTop, ∃ (m : ℕ) (e : (O)[X]),
    e.eval₂ j (x n) = x n ^ m * z from hz)
  have hf' : IsUnit (f n : A) := (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp
    (by rw [← Subring.coe_pow, LocalPerfectoid.ScottishBook.Step.at_zero f hf]; exact h₀)
  let a := (g n : A) * ↑hf'.unit⁻¹
  have hea : a * (f n : A) = (g n : A) := by unfold a; rw [mul_assoc, hf'.val_inv_mul, mul_one]
  have hap : a ^ (p ^ n) = u := by
    apply h₀.mul_right_cancel
    rw [he, ← LocalPerfectoid.ScottishBook.Step.at_zero f hf n, Subring.coe_pow, ← mul_pow, hea,
      ← Subring.coe_pow, LocalPerfectoid.ScottishBook.Step.at_zero g hg]
  have hu' : IsPowerBounded (l a) := IsPowerBounded.of_pow (pow_ne_zero n hp.out.ne_zero)
    (by rw [← map_pow, hap]; exact hu)
  have hax : algebraMap A S a * x n = 1 := by
    apply (hf'.map (algebraMap A S)).mul_left_cancel
    rw [← mul_assoc, ← map_mul, mul_comm _ a, hea, hx, mul_one]
  have hav : IsUnit (r a) := (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp
    (by rw [← map_pow, hap]; exact IsUnit.of_mul_eq_one _ hv)
  let b := (↑hav.unit⁻¹ : C)
  have hv' : IsPowerBounded b := by
    apply IsPowerBounded.of_pow (pow_ne_zero n hp.out.ne_zero)
    have eq : b ^ (p ^ n) = v := by
      apply (IsUnit.of_mul_eq_one _ hv).mul_left_cancel
      rw [hv, ← hap, map_pow, ← mul_pow, show r a * b = 1 from hav.mul_val_inv, one_pow]
    rwa [eq]
  have hb' : k (x n) = t b := by
    apply (hav.map t).mul_left_cancel
    rw [← comm, ← hk, ← map_mul, hax, map_one, hk, comm, ← map_mul, show r a * b =
      1 from hav.mul_val_inv, map_one]
  have h' : z = (algebraMap A S a) ^ m * e.eval₂ j (x n) := by
    rw [h, ← mul_assoc, ← mul_pow, hax, one_pow, one_mul]
  rw [h']
  clear h h'
  induction e using Polynomial.induction_on' with
  | add e d ie id =>
    rw [eval₂_add, mul_add, map_add]; exact add_mem ie id
  | monomial i c =>
    rw [eval₂_monomial, mul_left_comm]
    change k (algebraMap A S (c : A) * _) ∈ _
    rcases le_total i m with hle | hle
    · rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hax, one_pow, mul_one,
        map_mul, map_pow, hk, hk, ← map_pow, ← map_mul]
      exact (le_sup_left : ((powerBoundedSubring B).map s).toAddSubgroup ≤ image s t)
        ⟨_, mem_powerBoundedSubring.mpr (((mem_powerBoundedSubring.mp c.property).map_of_isTateRing
          hl.continuousAt).mul (hu'.pow _)), rfl⟩
    · rw [← Nat.sub_add_cancel hle, pow_add, mul_left_comm (algebraMap A S a ^ m), ← mul_pow, hax,
        one_pow, mul_one, map_mul, map_pow, hb', hk, comm, ← map_pow, ← map_mul]
      exact (le_sup_right : ((powerBoundedSubring C).map t).toAddSubgroup ≤ image s t)
        ⟨_, mem_powerBoundedSubring.mpr (((mem_powerBoundedSubring.mp c.property).map_of_isTateRing
          hr.continuousAt).mul (hv'.pow _)), rfl⟩

end ScottishTwenty.Laurent
end
