module

public import LocalPerfectoid.Questions.Q33.Roots

/-! # Coefficients in the root tower and projection onto the base -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots

variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [CommRing A]

/-- Index of an old power of the root in a later basis. -/
def shift {n m : ℕ} (h : n ≤ m) : Fin (p ^ n) ↪ Fin (p ^ m) where
  toFun i := ⟨p ^ (m - n) * i.val, by
    have h' := Nat.mul_lt_mul_of_pos_left i.isLt (pow_pos hp.out.pos (m - n))
    rwa [Nat.pow_sub_mul_pow _ h] at h'⟩
  inj' _ _ he := Fin.ext (Nat.mul_left_cancel (pow_pos hp.out.pos _) (congrArg Fin.val he))

theorem shift_zero {n m : ℕ} (h : n ≤ m) :
    shift p h 0 = 0 := Fin.ext (Nat.mul_zero _)

theorem trans_basis {n m : ℕ} (h : n ≤ m) (i : Fin (p ^ n)) :
    trans p A n m h (basis p A n i) = basis p A m (shift p h i) := by
  rw [basis_apply, map_pow, trans_root, ← pow_mul, basis_apply]
  rfl

/-- The old coefficients are unchanged. -/
theorem repr_trans {n m : ℕ} (h : n ≤ m) (x : Stage p A n) (i : Fin (p ^ n)) :
    (basis p A m).repr (trans p A n m h x) (shift p h i) = (basis p A n).repr x i := by
  have he : ((basis p A m).coord (shift p h i)).comp (trans p A n m h).toLinearMap =
      (basis p A n).coord i := by
    apply (basis p A n).ext
    intro j
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, trans_basis, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    simp only [(shift p h).injective.eq_iff]
  exact DFunLike.congr_fun he x

/-- No new coefficients are introduced. -/
theorem repr_trans_zero {n m : ℕ} (h : n ≤ m) (x : Stage p A n) (i : Fin (p ^ m))
    (hi : i ∉ Set.range (shift p h)) :
    (basis p A m).repr (trans p A n m h x) i = 0 := by
  have he : ((basis p A m).coord i).comp (trans p A n m h).toLinearMap = 0 := by
    apply (basis p A n).ext
    intro j
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, trans_basis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun e ↦ hi ⟨j, e⟩)]
    rfl
  exact DFunLike.congr_fun he x

theorem trans_injective (n m : ℕ) (h : n ≤ m) :
    Function.Injective (trans p A n m h) := by
  intro x y he
  apply (basis p A n).repr.injective
  ext i
  rw [← repr_trans p A h, ← repr_trans p A h y, he]

theorem incl_injective (n : ℕ) : Function.Injective (incl p A n) :=
  DirectLimit.mk_injective (trans p A) (trans_injective p A) n

/-- Projection onto the integral exponents. -/
def proj : D0 p A →ₗ[A] A :=
  DirectLimit.Module.lift A ℕ (Stage p A) (trans p A) (fun n ↦ (basis p A n).coord 0)
    (fun _ _ h x ↦ by simpa only [shift_zero, Module.Basis.coord_apply] using repr_trans p A h x 0)

theorem proj_incl (n : ℕ) (x : Stage p A n) :
    proj p A (incl p A n x) = (basis p A n).repr x 0 := rfl

theorem incl_basis (n : ℕ) (i : Fin (p ^ n)) :
    incl p A n (basis p A n i) = u p A n ^ i.val := by
  rw [basis_apply, map_pow]
  rfl

theorem proj_basis (n : ℕ) (i : Fin (p ^ n)) :
    proj p A (u p A n ^ i.val) = if i = 0 then 1 else 0 := by
  rw [← incl_basis, proj_incl, Module.Basis.repr_self, Finsupp.single_apply]

theorem proj_one : proj p A 1 = 1 := by
  have h := proj_basis p A 0 0
  rw [Fin.val_zero, pow_zero, ite_eq_left rfl] at h
  exact h

theorem proj_algebraMap (a : A) : proj p A (algebraMap A (D0 p A) a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, proj_one, smul_eq_mul, mul_one]

theorem exists_repr (z : D0 p A) :
    ∃ n : ℕ, ∃ a : Fin (p ^ n) → A, z = ∑ i, a i • u p A n ^ i.val := by
  obtain ⟨n, x, rfl⟩ := exists_stage p A z
  refine ⟨n, (basis p A n).repr x, ?_⟩
  conv_lhs => rw [← (basis p A n).sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, incl_basis]

end ScottishThirtyThree.Roots
end
