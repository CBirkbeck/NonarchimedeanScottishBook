module

public import LocalPerfectoid.Questions.Q16.Universal
public import LocalPerfectoid.Questions.Q16.SheafAction

/-! # The v-sheaf quotient of the twisted interchange -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I) (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false)

abbrev vGluing := gluing p F (J := vTopology p) le_rfl I hI

include hl hr

/-- The interchange of the two copies of the glued adic space has
the computed effective quotient after passage to v-sheaves. -/
theorem v_quotient :
    ∃ q : (space p).obj (actionSpace F p I) ⟶ (vGluing p F I hI).Q,
      UniversalQuotient (fun _ ↦ True) ((space p).map σ) q ∧
      (vMap p (embed p F left) ≫ (space p).map (sheet F p I false)) ≫ q =
        (vGluing p F I hI).left ∧
      (vMap p (embed p F right) ≫ (space p).map (sheet F p I false)) ≫ q =
        (vGluing p F I hI).right := by
  let Q := vGluing p F I hI
  have he : vMap p (inc p F ∅) ≫ Q.left = vMap p (inc p F ∅) ≫ Q.right :=
    Q.kernel.ge (hI.fin Set.finite_empty)
  obtain ⟨u, ⟨hu, hv⟩, _⟩ := double_extend p F Q.left Q.right he
  have h₁ : (space p).map (sheet F p I false) ≫ (space p).map σ =
      (space p).map (sheet F p I true) := by rw [← (space p).map_comp, hl]
  have h₂ : (space p).map (sheet F p I true) ≫ (space p).map σ =
      (space p).map (sheet F p I false) := by rw [← (space p).map_comp, hr]
  exact Q.interchange (action_pushout p F I) h₁ h₂ (vMap p (embed p F left))
    (vMap p (embed p F right)) u hu hv (double_ext p F) (overlap_agreement p F I hI)

include hI in
theorem categorical_criterion {D : Sheaf (vTopology p) (Type 1) → Prop}
    (hD : Tests (c (J := vTopology p) p F) D) :
    (∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : D Q)
      (r : (space p).obj (actionSpace F p I) ⟶ Q), UniversalQuotient D ((space p).map σ) r) ↔
      HasTop (orth I) := by
  obtain ⟨_, hq, _⟩ := v_quotient p F I hI σ hl hr
  exact (vGluing p F I hI).categorical_iff hI hD hq

end ScottishSixteen.Support.Perf
end
