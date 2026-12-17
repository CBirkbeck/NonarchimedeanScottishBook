module

public import LocalPerfectoid.Questions.Q40.NodePowers
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Extension of Frobenius factorizations across a Cartier divisor

On a split node the cokernel of relative Frobenius has no torsion
with respect to any regular element of the base. We prove this directly
from the splitting, with no reducedness hypothesis on that base.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node
open LaurentPolynomial

variable {R : Type} [CommRing R] (t : R) (p : ℕ)

theorem smul_cancel {r : R} (hr : IsRegular r) {u v : Ring t}
    (h : r • u = r • v) : u = v := by
  have he (f : Ring t →ₐ[R] LaurentPolynomial R) : f u = f v := by
    apply hr.smul_right_injective (M := LaurentPolynomial R)
    change r • f u = r • f v
    rw [← map_smul, ← map_smul, h]
  rw [← recover_eq t u, ← recover_eq t v]
  change keep t (x t) 0 (left t u) + keep t (y t) 1 (right t u) =
    keep t (x t) 0 (left t v) + keep t (y t) 1 (right t v)
  rw [he (left t), he (right t)]

theorem powerMap_saturated (hp : 0 < p) {r : R} (hr : IsRegular r)
    {z : Ring t} (h : r • z ∈ (powerMap t p).range) :
    z ∈ (powerMap t p).range := by
  rw [AlgHom.mem_range] at h ⊢
  obtain ⟨u, hu⟩ := h
  refine ⟨retract t p z, smul_cancel t hr ?_⟩
  rw [← map_smul, ← map_smul, ← hu, retract_powerMap t p hp]

theorem powerMap_le_adjoin : (powerMap t p).range ≤
    Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p) := by
  rintro _ ⟨z, rfl⟩
  change powerMap t p z ∈ Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p)
  induction z using branch_induction with
  | hadd a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | hsmul r a ha =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ ha r
  | hx n =>
    rw [map_pow, powerMap_x]
    apply pow_mem
    exact Algebra.subset_adjoin ⟨x t, rfl⟩
  | hy n =>
    rw [map_pow, powerMap_y]
    apply pow_mem
    exact Algebra.subset_adjoin ⟨y t, rfl⟩

variable [hp : Fact p.Prime]

theorem powerMap_range (hc : (p : R) = 0) : (powerMap t p).range =
    Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p) := by
  refine le_antisymm (powerMap_le_adjoin t p) (Algebra.adjoin_le ?_)
  rintro _ ⟨z, rfl⟩
  change z ^ p ∈ (powerMap t p).range
  induction z using branch_induction with
  | hadd a b ha hb =>
    have h : (p : Ring t) = 0 := by
      rw [← map_natCast (algebraMap R (Ring t)), hc, map_zero]
    obtain ⟨w, hw⟩ := exists_add_pow_prime_eq hp.out a b
    rw [hw, h, zero_mul, zero_mul, zero_mul, add_zero]
    exact add_mem ha hb
  | hsmul r a ha =>
    rw [Algebra.smul_def r a, mul_pow]
    exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) ha
  | hx n =>
    rw [← pow_mul, mul_comm n, pow_mul]
    exact (AlgHom.mem_range _).mpr ⟨x (t ^ p) ^ n, by rw [map_pow, powerMap_x]⟩
  | hy n =>
    rw [← pow_mul, mul_comm n, pow_mul]
    exact (AlgHom.mem_range _).mpr ⟨y (t ^ p) ^ n, by rw [map_pow, powerMap_y]⟩

/-- One may test relative powers after clearing any power of a base
Cartier equation. In particular the equation may be the smoothing
parameter itself if it is regular before pulling back the model. -/
theorem adjoin_cartier (hc : (p : R) = 0) {r : R} (hr : IsRegular r)
    {z : Ring t} {k : ℕ}
    (h : r ^ k • z ∈ Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p)) :
    z ∈ Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p) := by
  rw [← powerMap_range t p hc] at h ⊢
  exact powerMap_saturated t p hp.out.pos (hr.pow k) h

/-- Extend the relative Frobenius factorization of an arbitrary affine
arrow to the whole node. Denominators need not have uniform exponents. -/
theorem factor_cartier (hc : (p : R) = 0) {r : R} (hr : IsRegular r)
    {A : Type} [CommRing A] [Algebra R A] (f : A →ₐ[R] Ring t)
    (h : ∀ a : A, ∃ k : ℕ, r ^ k • f a ∈
      Algebra.adjoin R (Set.range fun w : Ring t ↦ w ^ p)) :
    ∃! g : A →ₐ[R] Ring (t ^ p), (powerMap t p).comp g = f := by
  have hi := powerMap_injective t p hp.out.pos
  let e := AlgEquiv.ofInjective _ hi
  have hf (a : A) : f a ∈ (powerMap t p).range := by
    rw [powerMap_range t p hc]
    obtain ⟨k, hk⟩ := h a
    exact adjoin_cartier t p hc hr hk
  let f' := f.codRestrict _ hf
  let g := e.symm.toAlgHom.comp f'
  have hg : (powerMap t p).comp g = f := by
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply (f' a))
  refine ⟨g, hg, ?_⟩
  intro u hu
  ext a
  exact hi (DFunLike.congr_fun (hu.trans hg.symm) a)

end ScottishForty.Node
end
