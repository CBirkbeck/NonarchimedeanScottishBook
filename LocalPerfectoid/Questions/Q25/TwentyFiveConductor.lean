module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# A conductor obstruction for a singular curve

Let A ⊆ N be a finite-codimension extension, with N typically the
normalization. It suffices to have two independent sections 1,v of
the self-map modulo one regular conductor element. No freeness of the
map away from this divisor is used.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
variable {K N : Type*} [Field K] [CommRing N] [Algebra K N]

/-- Independence modulo a conductor divisor forces the normalization
defect to vanish. The coefficient of v must vanish modulo c in any
relation between 1 and v over the quotient by c. -/
theorem conductor_obstruction (A : Subalgebra K N) [FiniteDimensional K (N ⧸ A.toSubmodule)]
    (τ : N →ₐ[K] N) (hτ : ∀ a ∈ A, τ a ∈ A) {c v : N}
    (hc : IsLeftRegular c) (hcond : ∀ x : N, c * x ∈ A) (hv : v ∈ A)
    (hind : ∀ a ∈ A, ∀ b ∈ A, ∀ t ∈ A, v * τ a - τ b = τ c * t →
      ∃ y ∈ A, a = c * y) :
    A = ⊤ := by
  have detect (x y : N) (hxy : v * τ x - τ y ∈ A) : x ∈ A := by
    obtain ⟨z, hz, he⟩ := hind _ (hcond x) _ (hcond y) _ hxy (by
      rw [map_mul, map_mul, mul_left_comm, ← mul_sub])
    exact (hc he).symm ▸ hz
  let V := A.toSubmodule
  let T : (N ⧸ V) →ₗ[K] (N ⧸ V) :=
    V.mapQ V τ.toLinearMap (fun a ha ↦ hτ a ha)
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V z
    change T (Submodule.Quotient.mk x) = 0 at hz
    rw [show T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (τ x) from rfl,
      Submodule.Quotient.mk_eq_zero] at hz
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    apply detect x 0
    rw [map_zero, sub_zero]
    exact A.mul_mem hv hz
  apply top_unique
  intro x _
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective inj (Submodule.Quotient.mk (v * τ x))
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective V z
  apply detect x y
  apply (Submodule.Quotient.mk_eq_zero V).mp
  change V.mkQ (v * τ x - τ y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hz.symm

end ScottishTwentyFive
