module

public import LocalPerfectoid.Questions.Q20.DoubleTopology
public import LocalPerfectoid.Questions.Q20.BoundedIntegral
public import LocalPerfectoid.Questions.Q20.SwanLimit
public import LocalPerfectoid.Questions.Q20.SwanGeneral

/-! # The double of a perfectoid Tate ring along a closed radical ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {P : Type} [CommRing P] [UniformSpace P]
    [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
    [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]

/-- The double along a closed radical ideal, equipped with the subspace
topology from the direct product, is itself perfectoid. No finite
generation assumption on the ideal is needed. -/
theorem perfectoid (J : Ideal P) (hc : IsClosed (J : Set P)) (hr : J.IsRadical) :
    letI := isTateRing J
    letI := completeSpace J hc
    IsPerfectoidTateRing p (ring P J) := by
  have := isTateRing J
  have := completeSpace J hc
  have : IsUniform P := IsPerfectoidTateRing.isUniform p
  have := isUniform J
  have := integral J
  obtain ⟨w, hw⟩ := exists_parameter P
  have hs := swan P J (Laurent.perfectoid_swan (p := p)) hr
  have h := LocalPerfectoid.ScottishBook.problem20 p P (ring P J) hs w hw
  have hcont : Continuous (algebraMap P (ring P J)) :=
    (continuous_id.prodMk continuous_id).subtype_mk (fun x ↦ (ring P J).algebraMap_mem x)
  exact perfectoid_of_integral_lattice h hcont (integral_iff J)

end ScottishTwenty.Ordinary.Double
end
