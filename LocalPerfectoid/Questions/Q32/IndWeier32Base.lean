module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Quotient
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Preparation

/-!
# Coordinates on a Tate algebra with one extra variable

Use the standard scalar action of the restricted power series in the variables
indexed by σ on the series in Option σ. Splitting off the last variable turns
ordinary polynomial evaluation into the inclusion of polynomials among series.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndWeier32

open MvPowerSeries TauCeti.MvPowerSeries
local notation:max "Disc" σ:max K:max =>
  MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ => 1)

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (σ : Type)

/-- Specialize the native algebra instance to the unit polyradius. -/
scoped instance coeffAlgebra : Algebra (Disc σ K) (Disc (Option σ) K) :=
  MvPowerSeries.instAlgebraIsRestrictedSubringOption (c := fun _ : Option σ => 1)

scoped instance coeffTower : IsScalarTower K (Disc σ K) (Disc (Option σ) K) :=
  MvPowerSeries.instIsScalarTowerIsRestrictedSubringOption (c := fun _ : Option σ => 1)

abbrev inc : Disc σ K →ₐ[K] Disc (Option σ) K :=
  IsScalarTower.toAlgHom K (Disc σ K) (Disc (Option σ) K)

def var : Disc (Option σ) K := ⟨MvPowerSeries.X none,isRestricted_X _ _⟩

@[simp] theorem inc_X (i : σ) :
    inc K σ ⟨MvPowerSeries.X i,isRestricted_X _ _⟩ =
      ⟨MvPowerSeries.X (some i),isRestricted_X _ _⟩ := by
  apply (restrictedOptionEquiv (c := fun _ : Option σ => 1)).injective
  rw [inc,IsScalarTower.toAlgHom_apply,restrictedOptionEquiv_algebraMap]
  apply Subtype.ext
  rw [coe_restrictedOptionEquiv_X_some]
  rfl

@[simp] theorem norm_inc (a : Disc σ K) : ‖inc K σ a‖ = ‖a‖ := by
  rw [← norm_restrictedOptionEquiv,inc,IsScalarTower.toAlgHom_apply,
    restrictedOptionEquiv_algebraMap]
  exact TauCeti.PowerSeries.norm_C (c := 1) a

theorem isometry_inc : Isometry (inc K σ) :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm,← map_sub,norm_inc,dist_eq_norm]

theorem aeval_var (f : Polynomial (Disc σ K)) :
    Polynomial.aeval (var K σ) f =
      (restrictedOptionEquiv (c := fun _ : Option σ => 1)).symm
        (TauCeti.PowerSeries.polynomialToRestricted 1 f) := by
  have h : Polynomial.aeval (var K σ) =
      ((restrictedOptionCoeffAlgEquiv (c := fun _ : Option σ => 1)).symm.toAlgHom.comp
        (TauCeti.PowerSeries.polynomialToRestricted (R := Disc σ K) 1)) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
    apply (restrictedOptionCoeffAlgEquiv (c := fun _ : Option σ => 1)).injective
    rw [AlgEquiv.apply_symm_apply,restrictedOptionCoeffAlgEquiv_apply]
    apply Subtype.ext
    rw [var,coe_restrictedOptionEquiv_X_none,TauCeti.PowerSeries.coe_polynomialToRestricted,
      Polynomial.coe_X]
  rw [h,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,restrictedOptionCoeffAlgEquiv_symm_apply]

end LocalPerfectoid.ScottishBook.IndWeier32
