module
public import LocalPerfectoid.Questions.Q32.NilLocalizationBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Finite local algebras over an algebraically closed complete field -/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
noncomputable section
open IsLocalRing

variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] [Algebra K B] [ContinuousSMul K B] [Module.Finite K B] [IsLocalRing B]

theorem finite_local_split_of_residue
    (hr : Function.Bijective (algebraMap K (ResidueField B))) :
    ∃ d : SplitNil K B (Fin (Module.finrank K B)), d.inc = algebraMap K B := by
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  let e := AlgEquiv.ofBijective (Algebra.ofId K (ResidueField B)) hr
  let r : B →ₐ[K] ResidueField B :=
    { residue B with commutes' := fun k => IsScalarTower.algebraMap_apply K B _ k |>.symm }
  let a := e.symm.toAlgHom.comp r
  let b := Module.finBasis K B
  refine ⟨⟨algebraMap K B, a.toRingHom, continuous_algebraMap K B,
    a.toLinearMap.continuous_of_finiteDimensional, fun x => a.commutes x, ?_, b,
    fun i => (b.coord i).toAddMonoidHom,
    fun i => (b.coord i).continuous_of_finiteDimensional, ?_, ?_⟩,rfl⟩
  · intro y
    obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson B
    rw [ringJacobson_eq_maximalIdeal] at hn
    have hm : y - algebraMap K B (a y) ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff,map_sub]
      change r y - r (algebraMap K B (e.symm (r y))) = 0
      rw [r.commutes]
      exact sub_eq_zero.mpr (e.apply_symm_apply _).symm
    refine ⟨n,?_⟩
    have h := Ideal.pow_mem_pow hm n
    rw [hn] at h
    exact h
  · intro i x y
    exact (congrArg (b.coord i) (Algebra.smul_def x y).symm).trans ((b.coord i).map_smul x y)
  · intro y
    have h := b.sum_repr y
    simp only [Algebra.smul_def] at h
    exact h

theorem finite_local_split [IsAlgClosed K] :
    ∃ d : SplitNil K B (Fin (Module.finrank K B)), d.inc = algebraMap K B := by
  apply finite_local_split_of_residue
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end
end LocalPerfectoid.ScottishBook
