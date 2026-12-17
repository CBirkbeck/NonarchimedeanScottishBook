module

public import LocalPerfectoid.Questions.Q40.NodeCartier
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Detecting relative powers on a distinguished open

We clear denominators in both the coefficient algebra and the algebra
of relative powers. The equations in the original node then follow by
saturation, without assuming that the original base is reduced.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node

variable {R : Type} [CommRing R] (p : ℕ) (r : R)

section Localization

variable {B : Type} [CommRing B] [Algebra R B]
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (C : Type) [CommRing C] [Algebra R C] [Algebra S C] [Algebra B C]
    [IsScalarTower R S C] [IsScalarTower R B C]
    [IsLocalization.Away (algebraMap R B r) C]

theorem clear_aux (B : Type) [CommRing B] [Algebra R B] [Algebra B C]
    [IsScalarTower R B C] [IsLocalization.Away (algebraMap R B r) C]
    {x : C} (hx : x ∈ Algebra.adjoin S (Set.range fun z : C ↦ z ^ p)) :
    ∃ (k : ℕ) (z : B), z ∈ Algebra.adjoin R (Set.range fun w : B ↦ w ^ p) ∧
      x * algebraMap R C r ^ k = algebraMap B C z := by
  let P := Algebra.adjoin R (Set.range fun z : B ↦ z ^ p)
  have h (n : ℕ) : algebraMap R B r ^ n ∈ P := pow_mem (P.algebraMap_mem r) n
  have he := IsScalarTower.algebraMap_apply R B C r
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (algebraMap R B r) y
    refine ⟨n * p, z ^ p, Algebra.subset_adjoin ⟨z, rfl⟩, ?_⟩
    rw [pow_mul, ← mul_pow, he, hz, map_pow]
  | algebraMap a =>
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj r a
    refine ⟨n, algebraMap R B b, P.algebraMap_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply R S C, ← map_pow, ← map_mul, hb,
      ← IsScalarTower.algebraMap_apply R S C, IsScalarTower.algebraMap_apply R B C]
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨n + m, a * algebraMap R B r ^ m + b * algebraMap R B r ^ n,
      P.add_mem (P.mul_mem ha (h m)) (P.mul_mem hb (h n)), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← he, ← hx, ← hy,
      add_mul, pow_add, ← mul_assoc, ← mul_assoc, mul_right_comm y]
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, ha, hx⟩ := hx
    obtain ⟨m, b, hb, hy⟩ := hy
    refine ⟨n + m, a * b, P.mul_mem ha hb, ?_⟩
    rw [map_mul, ← hx, ← hy, pow_add, mul_mul_mul_comm]

theorem clear_away {z : B}
    (hz : algebraMap B C z ∈ Algebra.adjoin S (Set.range fun w : C ↦ w ^ p)) :
    ∃ k : ℕ, r ^ k • z ∈ Algebra.adjoin R (Set.range fun w : B ↦ w ^ p) := by
  obtain ⟨n, b, hb, h⟩ := clear_aux p r S C B hz
  rw [IsScalarTower.algebraMap_apply R B C, ← map_pow, ← map_mul] at h
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (algebraMap R B r) h
  refine ⟨m + n, ?_⟩
  rw [Algebra.smul_def (r ^ (m + n)) z, map_pow, pow_add, mul_assoc, mul_comm _ z, hm]
  exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) hb

end Localization

variable (t : R) [Fact p.Prime]
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (C : Type) [CommRing C] [Algebra R C] [Algebra S C] [Algebra (Ring t) C]
    [IsScalarTower R S C] [IsScalarTower R (Ring t) C]
    [IsLocalization.Away (algebraMap R (Ring t) r) C]

theorem adjoin_of_away (hc : (p : R) = 0) (hr : IsRegular r)
    {z : Ring t} (h : algebraMap (Ring t) C z ∈
      Algebra.adjoin S (Set.range fun w : C ↦ w ^ p)) :
    z ∈ Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p) := by
  obtain ⟨k, hk⟩ := clear_away p r S C h
  exact adjoin_cartier t p hc hr hk

/-- An affine arrow from the split node factors uniquely through
relative Frobenius if it does so on the indicated base open. -/
theorem factor_of_away (hc : (p : R) = 0) (hr : IsRegular r)
    {A : Type} [CommRing A] [Algebra R A] (f : A →ₐ[R] Ring t)
    (h : ∀ a : A, algebraMap (Ring t) C (f a) ∈
      Algebra.adjoin S (Set.range fun w : C ↦ w ^ p)) :
    ∃! g : A →ₐ[R] Ring (t ^ p), (powerMap t p).comp g = f :=
  factor_cartier t p hc hr f (fun a ↦ clear_away p r S C (h a))

end ScottishForty.Node
end
