module

public import LocalPerfectoid.Questions.Q25.ClosurePresentation
public import TauCeti.Analysis.Normed.Field.IsAlgClosed
public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic

/-! # The actual completed algebraic closure -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "C" => CompletedAlgClosure K

theorem dense_alg : Dense {x : C | IsIntegral K x} := by
  have h : DenseRange (algebraMap (SpectralAlgClosure K) C) :=
    UniformSpace.Completion.denseRange_coe
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  exact (Algebra.IsIntegral.isIntegral (R := K) x).map
    (IsScalarTower.toAlgHom K (SpectralAlgClosure K) C)

/-- The completed algebraic closure of the base field is perfectoid. -/
theorem closed_perfectoid : IsPerfectoidField p C := by
  obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
    (IsPerfectoidField.norm_natCast_lt_one p K) p
  let w : powerBoundedSubring C :=
    ⟨algebraMap K C v, mem_powerBoundedSubring.mpr
      (isPowerBounded_iff_norm_le_one.mpr (by rw [norm_algebraMap']; exact hv'.le))⟩
  have hw : ‖(w : C)‖ = ‖v‖ := norm_algebraMap' _ _
  have hu : IsPseudoUniformizer (w : C) :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp (hw ▸ hv), hw.trans_lt hv'⟩
  apply isPerfectoidField_iff_isPerfectoidTateRing.mpr
  refine IsPerfectoidTateRing.of_surjective w hu ?_ ?_
  · rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_natCast, Subring.coe_pow,
      norm_pow, hw, ← map_natCast (algebraMap K C), norm_algebraMap']
    exact hpv.le
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) hp.out.pos
  have hm : y ∈ powerBoundedSubring C := by
    apply mem_powerBoundedSubring.mpr
    exact IsPowerBounded.of_pow hp.out.ne_zero
      (by rw [hy]; exact mem_powerBoundedSubring.mp x.property)
  refine ⟨⟨y, hm⟩, ?_⟩
  rw [show (⟨y, hm⟩ : powerBoundedSubring C) ^ p = x from
      Subtype.ext ((Subring.coe_pow _ _ _).trans hy), sub_self]
  exact dvd_zero _

end ScottishTwentyFive.Eventual.Geometric
end
