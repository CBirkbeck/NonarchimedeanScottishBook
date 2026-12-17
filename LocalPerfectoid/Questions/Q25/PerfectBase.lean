module

public import LocalPerfectoid.Questions.Q25.FieldExtension
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic

/-! # Galois overfields over a perfectoid field -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

include p in
theorem perfect_base : PerfectField K := by
  rcases CharP.exists' K with h | ⟨q, hq, hc⟩
  · infer_instance
  · have hp0 : (p : K) = 0 := by
      by_contra hn
      have : CharP (powerBoundedSubring K) q :=
        (CharP.charP_iff_prime_eq_zero hq.out).mpr
          (Subtype.ext (show (q : K) = 0 from CharP.cast_eq_zero K q))
      have hu : IsUnit (p : powerBoundedSubring K) :=
        (CharP.isUnit_natCast_iff hq.out).mpr (fun h ↦ hn ((CharP.cast_eq_zero_iff K q p).mpr h))
      have hd := (powerBoundedSubring.dvd_iff_norm_le).mp (show (p : powerBoundedSubring K) ∣
        1 from hu.dvd)
      rw [Subring.coe_natCast, Subring.coe_one, norm_one] at hd
      exact (IsPerfectoidField.norm_natCast_lt_one p K).not_ge hd
    have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
    have := (isPerfectoidField_iff_perfectRing (K := K) (p := p)).mp
      (inferInstance : IsPerfectoidField p K)
    exact PerfectRing.toPerfectField K p

include p in
/-- Reduce a claim independent of the norm on the intermediate field
to an ambient finite Galois extension equipped with its spectral norm. -/
theorem via_closure (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] (P : Prop)
    (H : ∀ (L : Type) [NontriviallyNormedField L] [NormedAlgebra K L] [Algebra M L]
      [IsScalarTower K M L] [FiniteDimensional K L] [FiniteDimensional M L]
      [IsGalois K L] [IsGalois M L], P) : P := by
  have := perfect_base K p
  let L := IntermediateField.normalClosure K M (AlgebraicClosure M)
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional M L := Module.Finite.of_restrictScalars_finite K M L
  have : IsGalois K L := IsGalois.normalClosure K M _
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let := spectralNorm.nontriviallyNormedField K L
  let := spectralNorm.normedAlgebra K L
  exact H L

end ScottishTwentyFive.Eventual
end
