module

public import LocalPerfectoid.Questions.Q25.ClosureTate

/-! # The canonical comparison for a scalar-extended presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K C A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra C B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π)
    (τ : ↥(Disc.Tate (Fin n) C) →ₐ[C] B) (hτ : Surjective τ)
    (hj : RingHom.ker τ.toRingHom = Ideal.map (change C n) (RingHom.ker π.toRingHom))
    (hC : Dense {x : C | IsIntegral K x}) (f : A →ₐ[K] A)

section Map

variable [Algebra K B] [IsScalarTower K C B]

include hπ hτ hj hC in
/-- Scalar extension from any strict presentation lifts the dynamics,
has dense finite stages and extends all contractive geometric characters. -/
theorem presented_data :
    ∃ (q : A →ₐ[K] B) (g : B →ₐ[C] B),
      Dense (finitePart (C := C) q : Set B) ∧
      (∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
        ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a) ∧
      (∀ a, q (f a) = g (q a)) ∧ Continuous q := by
  obtain ⟨q, hq, he⟩ := structure_map π hπ τ hτ hj
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩
  have := hA.isNoetherianRing
  obtain ⟨g, hg⟩ := scalar_lift π hπ τ hτ hj q he (q.comp f) (hq.comp (hA.continuous_algHom f))
  refine ⟨q, g, dense_finitePart q hC (generated π τ hτ q he), ?_, fun a ↦ (hg a).symm, hq⟩
  intro x hx
  have hx' : Continuous x := by
    let y := x.toLinearMap.mkContinuous 1 (fun a ↦ by
      rw [one_mul]
      exact (hx a).trans (hA.supSeminorm_le_norm a))
    exact y.continuous
  exact scalar_lift π hπ τ hτ hj q he x hx'

end Map

variable [Nontrivial A] [IsAlgClosed C] (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

include hπ hτ hj hC hf in
/-- The geometric affinoid is specified only by extending the original
ideal of relations. The same lifted endomorphism tests both properties. -/
theorem presented :
    ∃ g : B →ₐ[C] B,
      (AffinoidLimit f.toRingHom p ↔ ∃ δ : ℝ, δ < 1 ∧ Approx g p (· ≤ δ)) ∧
      (Condition ((isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩) f p ↔ Approx g p (· < 1)) := by
  let := NormedAlgebra.restrictScalars K C B
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩
  have hB : IsAffinoidAlgebra C B := (isAffinoidAlgebra_iff _ _).mpr ⟨n, τ, hτ⟩
  obtain ⟨q, g, hd, hc, he, hq⟩ := presented_data π hπ τ hτ hj hC f
  exact ⟨g, geometric_iff hA f hf p hB g q hd hc he hq,
    geometric_test hA f p hB g q hd hc he hq⟩

include hπ hτ hj hC hf in
/-- A distinguished presentation after geometric base change implies
sufficiency of the bounded test on the original canonical reduction. -/
theorem presented_test [Nontrivial B] [IsPerfectoidField p C] (hB : IsAffinoidAlgebra C B)
    {I : Type} [Fintype I] (u : ↥(Disc.Tate I C) →ₐ[C] B)
    (hu : Surjective (u.powerBoundedMap (isAffinoidAlgebra_tate (K := C) (σ := I)) hB)) :
    AffinoidLimit f.toRingHom p ↔ Condition ((isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩) f p := by
  let := NormedAlgebra.restrictScalars K C B
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩
  obtain ⟨q, g, hd, hc, he, hq⟩ := presented_data π hπ τ hτ hj hC f
  exact via_geometric hA f hf p hB g q hd hc he hq u hu

end ScottishTwentyFive.Eventual.Geometric
end
