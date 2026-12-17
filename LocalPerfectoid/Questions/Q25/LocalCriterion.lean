module

public import LocalPerfectoid.Questions.Q25.GaussStability
public import LocalPerfectoid.Questions.Q25.LocalCharts
public import LocalPerfectoid.Questions.Q25.LocalPower
public import LocalPerfectoid.Questions.Q25.LocalNecessity
public import LocalPerfectoid.Questions.Q25.PathImage

/-! # From pointwise and local conditions to globally dense perfectoid limits -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "σ" => f.toRingHom

include hf in
/-- Pointwise approximation by fractions of arbitrary depth detects the
bounded test on the original reduction, even for a noninjective self-map. -/
theorem path_iff : PathPowers σ p ↔ Condition hA f p := by
  refine ⟨fun H ↦ ?_, path_powers hA f p⟩
  apply (Stable.affinoid_iff p hA f hf).mp
  have := hA.isNoetherianRing
  obtain ⟨n, hn⟩ := stabilizes f
  have := hA.isClosed_ideal (equations f n)
  have := nontrivial f n
  have := reduced f n
  let := IsTateRing.of_normedAlgebra K (Q f n)
  apply (image_iff hA f n p).mpr
  apply (Stable.affinoid_iff p (hA.quotient _) (next f n) (Eventual.finite f n hf)).mpr
  apply (condition_iff (hA.quotient _) (next f n) p).mpr
  apply (Affinoid.reduction_criterion (hA.quotient _) (next f n) (Eventual.finite f n hf)
    (injective f n hn) p).mpr
  exact of_path_powers (hA.quotient _) (next f n) (Eventual.finite f n hf) (injective f n hn) p
    (path_image hA f p n H)

variable [IsTateRing A]

include hf in
/-- One perfectoid chart through each path suffices. Density can use
sections on finite-stage opens and the charts need not be identified. -/
theorem local_iff : LocallyDense σ p ↔ Condition hA f p :=
  ⟨fun H ↦ (path_iff hA f hf p).mp H.path_powers,
    fun H ↦ locallyDense_of_affinoid σ p ((Stable.affinoid_iff p hA f hf).mpr H)⟩

include hA hf in
/-- Equivalence of the existence tests, without prescribing the global model. -/
theorem local_iff_global : LocallyDense σ p ↔ AffinoidLimit σ p :=
  (local_iff hA f hf p).trans (Stable.affinoid_iff p hA f hf).symm

end ScottishTwentyFive.Eventual.Local
end
