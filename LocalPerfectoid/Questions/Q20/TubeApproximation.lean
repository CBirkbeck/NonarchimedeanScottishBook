module
public import TauCeti.RingTheory.Perfectoid.Integral.Approximation
import all TauCeti.RingTheory.Perfectoid.Integral.Approximation

/-! # Simultaneous approximation and coefficient congruence -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Function TauCeti TauCeti.Perfectoid WittVector

variable {M : Type} [CommRing M] {p : ℕ} [hp : Fact p.Prime]

def Approx (p : ℕ) (j : ℕ) (f g : M) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation M Γ),
    (∀ b : M, v b ≠ 0 → ∃ n : ℕ, ∀ c : M, v ((p : M) ^ n * c) < v b) →
    (∀ a, v a ≤ 1) → v (f - g) ≤ v p * max (v g) (v p ^ j)

open IsIntegralPerfectoid in
/-- Retain divisibility by p as well as the simultaneous valuative estimates
from the Witt vector construction of the integral approximation lemma. -/
theorem approximate [IsIntegralPerfectoid p M] (f : M) (j : ℕ) :
    ∃ q : ℕ → M, (∀ n, q (n + 1) ^ p = q n) ∧ (p : M) ∣ f - q 0 ∧ Approx p j f (q 0) := by
  cases subsingleton_or_nontrivial M with
  | inl h =>
    refine ⟨fun _ ↦ 0, fun n ↦ Subsingleton.elim _ _, ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    intro Γ _ v hv hle
    rw [Subsingleton.elim f 0, sub_zero, map_zero]
    exact zero_le
  | inr h =>
    have : Fact ¬ IsUnit (p : M) := ⟨not_isUnit_natCast⟩
    obtain ⟨z, rfl, hz⟩ := exists_fontaineTheta_eq_forall_le.{0} (p := p) f j
    obtain ⟨s, hs, hsh⟩ := exists_eq_teichmuller_add_natCast_mul z
    let x := z.teichmullerCoeff 0
    have he : fontaineTheta M p z - x.untilt = (p : M) * fontaineTheta M p s := by
      rw [sub_eq_iff_eq_add', ← fontaineTheta_teichmuller_add_natCast_mul, ← hs]
    refine ⟨fun n ↦ PreTilt.untilt ((frobeniusEquiv (PreTilt M p) p).symm^[n] x),
      PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow x, ⟨_, he⟩, ?_⟩
    intro Γ _ v hv hle
    change v (fontaineTheta M p z - x.untilt) ≤ v p * max (v x.untilt) (v p ^ j)
    rw [he, map_mul]
    refine mul_le_mul_right (Valuation.map_fontaineTheta_le hv fun n ↦ ?_) _
    simpa only [Valuation.preTilt_apply, hsh, x] using hz Γ v hv hle (n + 1)

end ScottishTwenty.Purity.Tube
end
