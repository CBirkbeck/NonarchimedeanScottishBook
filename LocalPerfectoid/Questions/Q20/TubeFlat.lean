module
public import LocalPerfectoid.Questions.Q20.TubeComplete
public import LocalPerfectoid.Questions.Q20.FlatTube

/-! # Faithful flatness of all levels over every nilpotent thickening -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {R M : Type} [CommRing R] [CommRing M] [Algebra R M] {π : R} {p : ℕ} [hp : Fact p.Prime]
local notation "t" => algebraMap R M π
variable (hmr : (algebraMap R M π) ∈ M⁰) (hmd : (algebraMap R M π) ^ p ∣ (p : M))
  (hmf : Bijective (frobeniusModPow p hmd))
    (u : ℕ → M) (hu : ∀ n, u (n + 1) ^ p = u n) (hu₀ : u 0 = (algebraMap R M π))
    (F : R[X]) (z : M)
    (Q : ℕ → ℕ → M) (hq : ∀ k n, Q k (n + 1) ^ p = Q k n)
    (h : ∀ k a, (algebraMap R M π) ∣ Q k 0 * a → (algebraMap R M π) ∣ a)
      (ha : ∀ k, Approx p (k + 2) (aeval z F) (Q k 0))
    (K : Type) [CommRing K] [Algebra M K] [Algebra R K] [IsScalarTower R M K]
    [IsLocalization.Away (algebraMap R M π) K]

local notation "x" => (fun k : ℕ ↦ frac u (Q k) hu hu₀ (k + 1) K)
local notation "S" => (fun k : ℕ ↦ chain M (x k))

open TensorProduct
include hmr hq h in
theorem level_flat (hf : FlatAt π M)
    (hc : ∀ k, t ∣ Q k 0 - aeval z F)
    (hr : ∀ (E : Type) [CommRing E] [Algebra R E], IsNilpotent (algebraMap R E π) →
      IsRegular ((1 : E) ⊗ₜ[R] (aeval z F)))
    (hn : ∀ (E : Type) [CommRing E] [Algebra R E] [Nontrivial E],
      IsNilpotent (algebraMap R E π) → ¬IsUnit ((1 : E) ⊗ₜ[R] (aeval z F))) (k : ℕ) :
    FlatAt π (S k) := by
  apply FlatAt.iSup _ (increasing (x k) (next u (Q k) hu hu₀ (hq k) (k + 1) K))
  intro i
  obtain ⟨hu', hq'⟩ := pair_at u (Q k) hu hu₀ (hq k) hmr (h k) (k + 1) i
  refine hf.tube (u i ^ (k + 1)) (Q k i) (aeval z F) ⟨p ^ i, pow_pos hp.out.pos _, ?_⟩
    ⟨p ^ i, pow_pos hp.out.pos _, ?_⟩ hr hn (proj M (x k i)) (onto M _) ?_
  · rw [pow_right_comm, tower_pow hu, hu₀]
    exact dvd_pow_self _ (Nat.succ_ne_zero _)
  · rw [tower_pow (hq k)]
    exact hc k
  · exact kernel hu' hq' (IsLocalization.injective K (Submonoid.powers_le.mpr hmr))
      (equation u (Q k) hu hu₀ (k + 1) K i)

end ScottishTwenty.Purity.Tube
end
