module
public import LocalPerfectoid.Questions.Q20.TubeComplete

/-! # Completion of the nested family -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

set_option maxHeartbeats 1300000


variable {R M : Type} [CommRing R] [CommRing M] [Algebra R M] {π : R} {p : ℕ} [hp : Fact p.Prime]
local notation "t" => algebraMap R M π
variable (hmr : (algebraMap R M π) ∈ M⁰) (hmd : (algebraMap R M π)^p ∣ (p:M)) (hmf : Bijective (frobeniusModPow p hmd))
    (u : ℕ → M) (hu : ∀ n, u (n+1)^p = u n) (hu₀ : u 0 = (algebraMap R M π))
    (F : R[X]) (z : M)
    (Q : ℕ → ℕ → M) (hq : ∀ k n, Q k (n+1)^p = Q k n)
    (h : ∀ k a, (algebraMap R M π) ∣ Q k 0*a → (algebraMap R M π) ∣ a) (ha : ∀ k, Approx p (k+2) (aeval z F) (Q k 0))
    (K : Type) [CommRing K] [Algebra M K] [Algebra R K] [IsScalarTower R M K]
    [IsLocalization.Away (algebraMap R M π) K]

local notation "x" => (fun k : ℕ ↦ frac u (Q k) hu hu₀ (k+1) K)
local notation "S" => (fun k : ℕ ↦ chain M (x k))

include hmr hmf hq h ha in
theorem put_together (hflat : ∀ k, FlatAt π ↥(S k)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C), FlatAt π C ∧
      algebraMap R C π ∈ C⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R C π}) C ∧
      (∃ h : (algebraMap R C π)^p ∣ (p:C), Bijective (frobeniusModPow p h)) ∧
      ∃ y : C, aeval y F = 0 := by
  let D := ⨆ k, S k
  have hm := nested hmd hmf u hu hu₀ Q hq hmr h K ha
  have hl := levels_bijective hmd hmf u hu hu₀ Q hq hmr h K ha
  have hg := level_divisible hmd hmf u hu hu₀ Q hq hmr h K ha
  have he : algebraMap R D π = algebraMap M D t := IsScalarTower.algebraMap_apply _ _ _ _
  refine complete (p := p) (FlatAt.iSup S hm hflat) ?_ ?_ ?_ F (algebraMap M D z) ?_
  · rw [he]
    exact regular (π := t) D
  · rw [he]
    exact base_dvd hmd D
  · generalize_proofs h'
    revert h'
    rw [he]
    exact fun _ ↦ hl
  · intro n
    rw [he]
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom R M D) z F).symm ▸ hg n

end ScottishTwenty.Purity.Tube
end
