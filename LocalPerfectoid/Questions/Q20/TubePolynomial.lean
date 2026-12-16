module
public import LocalPerfectoid.Questions.Q20.TubeComplete

/-! # Approximating a monic equation in the completed monoid algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

set_option maxHeartbeats 3200000


variable {R : Type} [CommRing R] {π : R} {p : ℕ} [hp : Fact p.Prime]
    (hr : π ∈ R⁰) (hd : π^p ∣ (p:R)) (hf : Bijective (frobeniusModPow p hd))
    (u : ℕ → R) (hu : ∀ n, u (n+1)^p = u n) (hu₀ : u 0 = π)
    {F : R[X]} (hF : F.Monic)

local notation "M" => perfectPoly π
local notation "t" => algebraMap R M π
local notation "P" => aeval (T π) F

omit hp in
lemma coefficient_tower (a : ℕ → R) (ha : ∀ n, a (n+1)^p = a n) :
    ∀ n, (algebraMap R M (a (n+1)))^p = algebraMap R M (a n) := by
  intro n
  rw [←map_pow,ha]

include hr hd hf hF in
theorem choices :
    ∃ Q : ℕ → ℕ → M, (∀ k n, Q k (n+1)^p = Q k n) ∧
      (∀ k, t ∣ Q k 0 - P) ∧ (∀ k a, t ∣ Q k 0*a → t ∣ a) ∧
      (∀ k, Approx p (k+2) P (Q k 0)) := by
  have := perfectPoly_perfectoid hr hd hf
  choose Q hq hc ha using fun k : ℕ ↦ approximate (p := p) P (k+2)
  have hπ := (dvd_pow_self t hp.out.ne_zero).trans (perfectPoly_dvd hd)
  refine ⟨Q,hq,fun k ↦ dvd_sub_comm.mpr (hπ.trans (hc k)),?_,ha⟩
  intro k a h
  apply T_dvd π hF
  have hb := dvd_mul_of_dvd_left (hπ.trans (hc k)) a
  rw [sub_mul] at hb
  simpa only [sub_add_cancel] using dvd_add hb h


end ScottishTwenty.Purity.Tube
end
