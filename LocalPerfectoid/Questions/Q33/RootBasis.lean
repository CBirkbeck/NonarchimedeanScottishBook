module

public import LocalPerfectoid.Questions.Q33.RootIndex

/-! # The global power basis over the base ring -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots

variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [CommRing A]

/-- Coordinates at one stage, indexed by their fractional exponents. -/
def atLevel (n : ℕ) : Stage p A n →ₗ[A] (Index p →₀ A) :=
  (Finsupp.lmapDomain A A (slot p n)).comp (basis p A n).repr.toLinearMap

theorem atLevel_basis (n : ℕ) (i : Fin (p ^ n)) :
    atLevel p A n (basis p A n i) = Finsupp.single (slot p n i) 1 := by
  rw [atLevel, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem atLevel_trans {n m : ℕ} (h : n ≤ m) (x : Stage p A n) :
    atLevel p A m (trans p A n m h x) = atLevel p A n x := by
  have he : (atLevel p A m).comp (trans p A n m h).toLinearMap = atLevel p A n := by
    apply (basis p A n).ext
    intro i
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, trans_basis,
      atLevel_basis, atLevel_basis, slot_shift]
  exact DFunLike.congr_fun he x

def coeff : D0 p A →ₗ[A] (Index p →₀ A) :=
  DirectLimit.Module.lift A ℕ (Stage p A) (trans p A) (atLevel p A)
    (fun _ _ h ↦ atLevel_trans p A h)

theorem coeff_incl (n : ℕ) (x : Stage p A n) :
    coeff p A (incl p A n x) = atLevel p A n x := rfl

theorem coeff_basis (n : ℕ) (i : Fin (p ^ n)) :
    coeff p A (u p A n ^ i.val) = Finsupp.single (slot p n i) 1 := by
  rw [← incl_basis, coeff_incl, atLevel_basis]

theorem coeff_bijective : Function.Bijective (coeff p A) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨n, x, rfl⟩ := exists_stage p A z
    have he : Function.Injective (atLevel p A n) :=
      (Finsupp.mapDomain_injective (slot p n).injective).comp (basis p A n).repr.injective
    rw [show x = 0 from he (by rw [map_zero]; exact hz), map_zero]
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | single r a =>
    obtain ⟨n, i, rfl⟩ := exists_slot p r
    exact ⟨a • u p A n ^ i.val, by rw [map_smul, coeff_basis, Finsupp.smul_single_one]⟩

/-- Powers of p of fractional exponent form a basis, including in residue
characteristic p and over nonreduced base rings. -/
def powerBasis : Module.Basis (Index p) A (D0 p A) :=
  .ofRepr (LinearEquiv.ofBijective (coeff p A) (coeff_bijective p A))

theorem powerBasis_repr (z : D0 p A) : (powerBasis p A).repr z = coeff p A z := rfl

theorem powerBasis_slot (n : ℕ) (i : Fin (p ^ n)) :
    powerBasis p A (slot p n i) = u p A n ^ i.val := by
  apply (powerBasis p A).repr.injective
  rw [Module.Basis.repr_self, powerBasis_repr, coeff_basis]

theorem powerBasis_zero : powerBasis p A 0 = 1 := by
  rw [← slot_zero p 0, powerBasis_slot, Fin.val_zero, pow_zero]

theorem proj_powerBasis (r : Index p) :
    proj p A (powerBasis p A r) = if r = 0 then 1 else 0 := by
  obtain ⟨n, i, rfl⟩ := exists_slot p r
  rw [powerBasis_slot, proj_basis]
  have he : slot p n i = 0 ↔ i = 0 := by
    rw [← slot_zero p n, (slot p n).injective.eq_iff]
  simp only [he]

theorem proj_eq_coeff (z : D0 p A) : proj p A z = (powerBasis p A).repr z 0 := by
  have he : proj p A = (powerBasis p A).coord 0 := by
    apply (powerBasis p A).ext
    intro i
    rw [proj_powerBasis, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact DFunLike.congr_fun he z

end ScottishThirtyThree.Roots
end
