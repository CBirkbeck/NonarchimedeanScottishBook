module
public import LocalPerfectoid.Questions.Q20.AffineCyclic

/-! # A reduced affine splitting algebra for an arbitrary radical equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

namespace Radical
open Polynomial

variable {m : ℕ} [NeZero m] {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {a : A} (z y : R) (hw : z ^ m = 1) (hy : y ^ m = algebraMap A R a)

def shifted (z : R) (g : Aff m) := aexp z g.u.val
def rotated (z y : R) (g : Aff m) := aexp z g.v * y

local notation "L" => Aff m → R
local notation "Z" => shifted (m := m) z
local notation "Y" => rotated (m := m) z y
local notation "D" => Algebra.adjoin A ({Z, Y} : Set L)

omit [NeZero m] in
include hw in
theorem shifted_pow : (Z) ^ m = 1 := by
  funext g
  change (z ^ g.u.val.val) ^ m = 1
  rw [pow_right_comm, hw, one_pow]

omit [NeZero m] in
include hw hy in
theorem rotated_pow : (Y) ^ m = algebraMap A (L) a := by
  funext g
  change (z ^ g.v.val * y) ^ m = algebraMap A R a
  rw [mul_pow, pow_right_comm, hw, one_pow, one_mul, hy]

omit [NeZero m] in
theorem shifted_sum (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)
    (i : ℕ) : (∑ k ∈ range m, ((Z) ^ i) ^ k) = if m ∣ i then (m : L) else 0 := by
  funext g
  let f := Pi.evalRingHom (fun _ : Aff m ↦ R) g
  change f (∑ k ∈ range m, ((Z) ^ i) ^ k) = f (if m ∣ i then (m : L) else 0)
  rw [map_sum, apply_ite f, map_zero, map_natCast]
  simp only [map_pow, show f (Z) = z ^ g.u.val.val from rfl, ← pow_mul z g.u.val.val i, hz]
  simp only [Nat.Coprime.dvd_mul_left ((ZMod.val_coe_unit_coprime g.u).symm)]

include hw in
theorem generators :
    ∃ (_ : MulSemiringAction (Aff m) (D)), SMulCommClass (Aff m) A (D) ∧
      ∀ (g : Aff m) (x : D) (k : Aff m), (g • x).val k = x.val (k * g) := by
  let u (g : Aff m) : (L) →ₐ[A] (L) :=
    AlgHom.pi (fun k ↦ Pi.evalAlgHom A (fun _ : Aff m ↦ R) (k * g))
  have hZ (g : Aff m) : u g (Z) = (Z) ^ g.u.val.val := by
    funext k
    exact aexp_mul z hw k.u.val g.u.val
  have hY (g : Aff m) : u g (Y) = (Z) ^ g.v.val * (Y) := by
    funext k
    change aexp z (k.v + k.u.val * g.v) * y = (aexp z k.u.val) ^ g.v.val * (aexp z k.v * y)
    rw [aexp_add z hw, aexp_mul z hw, mul_comm (aexp z k.v), mul_assoc]
  have h (g : Aff m) : (D) ≤ (D).comap (u g) := by
    apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · change u g (Z) ∈ D
      rw [hZ]
      exact pow_mem (Algebra.subset_adjoin (by simp)) _
    · have hx' : x = Y := hx
      subst x
      change u g (Y) ∈ D
      rw [hY]
      exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _) (Algebra.subset_adjoin (by simp))
  let s (g : Aff m) : (D) →ₐ[A] (D) :=
    ((u g).comp (D).val).codRestrict (D) fun x ↦ h g x.property
  let act : MulSemiringAction (Aff m) (D) := {
    smul g x := s g x
    one_smul x := Subtype.ext (funext fun k ↦ congrArg x.val (mul_one k))
    mul_smul g h x := Subtype.ext (funext fun k ↦ congrArg x.val (mul_assoc k g h).symm)
    smul_zero g := map_zero (s g)
    smul_add g := map_add (s g)
    smul_one g := map_one (s g)
    smul_mul g := map_mul (s g) }
  exact ⟨act, comm_of_fix (fun g b ↦ (s g).commutes b), fun _ _ _ ↦ rfl⟩

end Radical
end ScottishTwenty.Solvable
end
