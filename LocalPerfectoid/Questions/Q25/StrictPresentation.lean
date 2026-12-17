module

public import LocalPerfectoid.Questions.Q25.StrictFamily
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

/-! # Enlarging a Tate presentation with finitely many integral generators -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K

include hA in
theorem presentation (H : IntegralGenerators π) :
    ∃ (J : Type) (_ : Fintype J) (v : ↥(Disc.Tate J K) →ₐ[K] A),
      ∀ x, s x ≤ 1 → ∃ t, s t ≤ 1 ∧ v t = x := by
  obtain ⟨I, hI, a, ha, hspan⟩ := H
  let J := Fin (Fintype.card (Fin n ⊕ I))
  let e := Fintype.equivFin (Fin n ⊕ I)
  let U := Disc.Tate J K
  let incl : T →+* U := restrictedLift (φ := algebraMap K U) (continuous_algebraMap K U)
    (fun i : Fin n ↦ isPowerBounded_X (R := K) (e (Sum.inl i)))
  let ι : ↥T →ₐ[K] U := { incl with commutes' := restrictedLift_algebraMap _ _ }
  let y (i : J) : U := ⟨X i, isRestricted_X _ i⟩
  let b (j : J) := Sum.elim (fun i ↦ π (⟨X i, isRestricted_X _ i⟩ : T)) a (e.symm j)
  have hb (j : J) : IsPowerBounded (b j) := by
    let := IsTateRing.of_normedAlgebra K T
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [b, Equiv.symm_apply_apply]
    rcases i with i | i
    · exact (isPowerBounded_X (R := K) i).map_of_isTateRing
        (f := π.toRingHom) (hA.continuous_algHom π).continuousAt
    · exact hA.isPowerBounded_iff_supSeminorm_le_one.mpr (ha i)
  let w := restrictedLift (φ := algebraMap K A) (continuous_algebraMap K A) hb
  let v : ↥U →ₐ[K] A := { w with commutes' := restrictedLift_algebraMap _ _ }
  have he : w.comp incl = π.toRingHom := by
    refine isRestricted_subring_ringHom_ext_of_continuous
      ((continuous_restrictedLift _ _).comp (continuous_restrictedLift _ _))
      (hA.continuous_algHom π) ?_ ?_
    · intro c
      exact ((v.comp ι).commutes c).trans (π.commutes c).symm
    · intro i
      have hv : w (y (e (Sum.inl i))) = π (⟨X i, isRestricted_X _ i⟩ : T) := by
        exact (restrictedLift_X _ hb (e (Sum.inl i))).trans
          (by simp only [b, Equiv.symm_apply_apply, Sum.elim_inl])
      exact (congrArg w (restrictedLift_X _ _ i)).trans hv
  have hU : IsAffinoidAlgebra K U := isAffinoidAlgebra_tate
  refine ⟨J, inferInstance, v, fun x hx ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hspan x hx
  refine ⟨∑ i, ι (c i) * y (e (Sum.inr i)), ?_, ?_⟩
  · apply EqualChar.sum_le hU _ _ zero_le_one
    intro i
    have hle := isAffinoidAlgebra_tate.supSeminorm_map_le hU ι (c i)
    rw [supSeminorm_eq_norm (c i)] at hle
    exact (hU.supSeminorm_mul_le _ _).trans ((mul_le_of_le_one_right (supSeminorm_nonneg _)
      (hU.isPowerBounded_iff_supSeminorm_le_one.mp
        (isPowerBounded_X (R := K) (e (Sum.inr i))))).trans
        (hle.trans (hc i)))
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : v (y (e (Sum.inr i))) = a i :=
      (restrictedLift_X _ hb (e (Sum.inr i))).trans
      (by simp only [b, Equiv.symm_apply_apply, Sum.elim_inr])
    have hv' : v (ι (c i)) = π (c i) := DFunLike.congr_fun he _
    rw [map_mul, hv, hv']

end ScottishTwentyFive.Eventual.Stable
end
