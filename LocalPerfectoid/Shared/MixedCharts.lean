module

public import LocalPerfectoid.Shared.ManyFractions
public import LocalPerfectoid.Shared.MixedGood

/-!
# Perfectoidness of the eight completed mixed-characteristic charts

The coordinate conditions are preserved by both continuous comparison
maps. The induced comparison charts are perfectoid by the finite-fraction
theorem and the required completed rational localisations are continuous
retracts of them.
-/

public section
namespace LocalPerfectoid.Sparse.Coords.MixedModel

open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step

variable {F : Type} [NontriviallyNormedField F] {p : ℕ} [Fact p.Prime]
    {A : Coords F p} (M : A.MixedModel)
    [IsUltrametricDist F] [CompleteSpace F] [IsTateRing A.ring]

/-- Both comparison rings are perfectoid for the constructed model over
an algebraically closed normed field. No hypothesis on their localisations
is needed. -/
theorem perfectoid_charts
    (h : ∀ outer : Bool, letI := M.tate_comparison outer
                         letI := complete_comparison (A := A) outer
                         IsPerfectoidTateRing p (comparisonRing A outer))
    (P : PairOfDefinition A.ring) (i : CoverData.Index) : (M.data.chart i).Perfectoid P p := by
  obtain ⟨b,φ,ψ,hφ,hψ,he⟩ := M.factors P i
  let _ := M.tate_comparison b
  let _ := complete_comparison (A := A) b
  have := h b
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := comparisonRing A b)
  apply ScottishBook.perfectoid_chart_of_factor p _ P Q φ hφ ψ hψ he
  obtain ⟨hg,hf⟩ := M.good_chart i
  refine many p _ Q (hg.map φ hφ) ?_
  intro t ht
  obtain ⟨a,ha,rfl⟩ := ((M.data.chart i).mem_push_nums φ t).mp ht
  exact (hf a ha).map φ hφ

end LocalPerfectoid.Sparse.Coords.MixedModel
