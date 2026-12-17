module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.Algebra.Colimit.DirectLimit

/-! # Freely adjoining compatible roots of the prime

The finite stages retain their power bases over arbitrary coefficient rings.
The transition maps insert zeroes between coefficients, so even in the
presence of p-torsion they are injective.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyThree.Roots
open Polynomial

variable (p : ℕ) (A : Type) [CommRing A]

/-- The finite extension in which we adjoin one root. -/
abbrev Stage (n : ℕ) := AdjoinRoot (X ^ (p ^ n) - C (p : A))

def root (n : ℕ) : Stage p A n := AdjoinRoot.root _

theorem root_pow (n : ℕ) : root p A n ^ (p ^ n) = (p : Stage p A n) := by
  rw [root, AdjoinRoot.root_X_pow_sub_C_pow, map_natCast]

/-- Raising the later root to its prescribed power identifies the earlier one. -/
def trans (n m : ℕ) (h : n ≤ m) : Stage p A n →ₐ[A] Stage p A m :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (root p A m ^ (p ^ (m - n))) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← pow_mul, Nat.pow_sub_mul_pow _ h,
      root_pow]
    exact sub_eq_zero.mpr (map_natCast _ _).symm)

theorem trans_root {n m : ℕ} (h : n ≤ m) :
    trans p A n m h (root p A n) = root p A m ^ (p ^ (m - n)) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

instance : DirectedSystem (Stage p A) (fun {i j} h ↦ trans p A i j h) where
  map_self {i} x := by
    have he : trans p A i i le_rfl = AlgHom.id A _ := by
      apply AdjoinRoot.algHom_ext
      change trans _ _ _ _ _ (root p A i) = root p A i
      rw [trans_root, Nat.sub_self, pow_zero, pow_one]
    exact DFunLike.congr_fun he x
  map_map {k j i} hij hjk x := by
    have he : (trans p A j k hjk).comp (trans p A i j hij) =
        trans p A i k (hij.trans hjk) := by
      apply AdjoinRoot.algHom_ext
      change trans p A j k hjk (trans p A i j hij (root p A i)) =
        trans p A i k (hij.trans hjk) (root p A i)
      rw [trans_root, map_pow, trans_root, trans_root, ← pow_mul, ← pow_add,
        show k - j + (j - i) = k - i by omega]
    exact DFunLike.congr_fun he x

/-- The algebra of all finite expressions in the compatible roots. -/
abbrev D0 := DirectLimit (Stage p A) (trans p A)

def incl (n : ℕ) : Stage p A n →ₐ[A] D0 p A :=
  DirectLimit.Algebra.of (Stage p A) (trans p A) n

theorem incl_trans {n m : ℕ} (h : n ≤ m) (x : Stage p A n) :
    incl p A m (trans p A n m h x) = incl p A n x :=
  DirectLimit.Algebra.of_f (f := trans p A) h x

theorem exists_stage (z : D0 p A) : ∃ n x, incl p A n x = z := by
  induction z using DirectLimit.induction with
  | _ n x => exact ⟨n, x, rfl⟩

def u (n : ℕ) : D0 p A := incl p A n (root p A n)

theorem u_pow_level (n : ℕ) : u p A n ^ (p ^ n) = (p : D0 p A) := by
  rw [u, ← map_pow, root_pow, map_natCast]

theorem u_zero : u p A 0 = (p : D0 p A) := by
  simpa only [pow_zero, pow_one] using u_pow_level p A 0

theorem u_trans {n m : ℕ} (h : n ≤ m) : u p A m ^ (p ^ (m - n)) = u p A n := by
  rw [u, ← map_pow, ← trans_root p A h, incl_trans]
  rfl

theorem u_pow (n : ℕ) : u p A (n + 1) ^ p = u p A n := by
  simpa only [show n.succ - n = 1 by omega, pow_one] using u_trans p A (Nat.le_succ n)

variable [hp : Fact p.Prime]

lemma has_basis (n : ℕ) :
    ∃ b : Module.Basis (Fin (p ^ n)) A (Stage p A n), ∀ i, b i = root p A n ^ i.val := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    have := Module.subsingleton A (Stage p A n)
    exact ⟨.ofEquivFun (.ofSubsingleton _ _), fun _ ↦ Subsingleton.elim _ _⟩
  | inr h =>
    exact ⟨AdjoinRoot.basisXPowSubC _ _, AdjoinRoot.basisXPowSubC_apply _ _⟩

def basis (n : ℕ) := (has_basis p A n).choose

theorem basis_apply (n : ℕ) (i : Fin (p ^ n)) :
    basis p A n i = root p A n ^ i.val := (has_basis p A n).choose_spec i

end ScottishThirtyThree.Roots
end
