module
public import LocalPerfectoid.Questions.Q16.PerfTransfer

/-! # Quotients on the category of all perfectoid spaces -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Limits

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {J : GrothendieckTopology (Aff p)}

/-- The action on the affinoid restriction of a sheaf on all perfectoid spaces. -/
abbrev action {X : Sheaf (topology J) (Type 1)} (ρ : G →* End X) :=
  Orbit.along (basisEquiv J).symm ρ

/-- The two questions for pro-étale sheaves on all perfectoid spaces.
Both tests are performed solely on the affinoid basis. -/
theorem pro_quotient_tests {X : Sheaf (topology (proTopology p)) (Type 1)}
    (hX : Diamond X) (ρ : G →* End X) :
    (Diamond (colimit (SingleObj.functor ρ)) ↔ OrbitTest (action ρ)) ∧
    (HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX)) ↔
      ResponseTest Etale.Diamond (action ρ)) := by
  obtain ⟨h, k⟩ := Orbit.transfer Diamond Etale.Diamond (basisEquiv (proTopology p)).symm
    pro_iff (fun e ↦ Etale.diamond_iso e) hX ρ
  obtain ⟨s, t, _⟩ := Etale.quotient_tests ((pro_iff X).mp hX) (action ρ)
  exact ⟨h.trans s, k.trans t⟩

/-- The two questions for v-sheaves on all perfectoid spaces. -/
theorem v_quotient_tests {X : Sheaf (topology (vTopology p)) (Type 1)}
    (hX : Diamond X) (ρ : G →* End X) :
    (Diamond (colimit (SingleObj.functor ρ)) ↔ OrbitTest (action ρ)) ∧
    (HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX)) ↔
      ResponseTest Perf.Diamond (action ρ)) := by
  obtain ⟨h, k⟩ := Orbit.transfer Diamond Perf.Diamond (basisEquiv (vTopology p)).symm
    v_iff (fun e ↦ diamond_iso e) hX ρ
  obtain ⟨s, t, _⟩ := Perf.quotient_tests ((v_iff X).mp hX) (action ρ)
  exact ⟨h.trans s, k.trans t⟩

end ScottishSixteen.Support.Perf.Space
end
