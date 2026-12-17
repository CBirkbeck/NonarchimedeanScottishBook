module
public import LocalPerfectoid.Questions.Q15.Higher
public import LocalPerfectoid.Questions.Q15.RealField
public import LocalPerfectoid.Questions.Q15.FullValue

/-! # Classification of perfect valuation domains with coherent Witt vectors -/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open TauCeti UniformSpace ScottishFifteen

/-- For a chosen rank-one presentation both the norm group and the
spherical completeness of the completion are necessary and sufficient. -/
theorem problem15_normed (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [Algebra V K] [IsFractionRing V K]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x) :
    IsCoherentRing (WittVector p V) ↔
      (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ SphericallyCompleteSpace (Completion K) := by
  constructor
  · intro hc
    have hK := full_of_coherent p V K hv
    exact ⟨hK, (problem15_iff p V K hv hK).mp hc⟩
  rintro ⟨hK, hc⟩
  exact problem15 p V K hv hK

/-- Problem 15 over an arbitrary nonfield perfect valuation domain of
characteristic p. The right side includes the existence of a real norm
on its fraction field inducing the given valuation ring. -/
theorem problem15_classification (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V]
    [IsDomain V] [ValuationRing V] [CharP V p] [PerfectRing V p] (hn : ¬ IsField V) :
    IsCoherentRing (WittVector p V) ↔
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : Algebra V K) (_ : IsFractionRing V K),
        (∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x) ∧
        (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ SphericallyCompleteSpace (Completion K) := by
  constructor
  · intro hc
    obtain ⟨K, _, _, _, _, hv⟩ := real_field V hn (fun h ↦ higher p h hc)
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hv,
      (problem15_normed p V K hv).mp hc⟩
  rintro ⟨K, _, _, _, _, hv, hK, hs⟩
  exact problem15 p V K hv hK

end LocalPerfectoid.ScottishBook
