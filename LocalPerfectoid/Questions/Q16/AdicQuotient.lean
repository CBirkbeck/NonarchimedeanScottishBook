module
public import LocalPerfectoid.Questions.Q16.Probes

/-! # The categorical quotient of the twisted action in adic spaces -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Twisted
open TauCeti CategoryTheory TopologicalSpace
open ScottishSixteen.Support ScottishSixteen.OpenGlue
open ScottishSixteen.ProfiniteChart
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) {Y : AdicSpace.{0}}

theorem factor (hI : SupportIdeal I) (g : chart F p Double ⟶ Y)
    (h : j F p I ≫ g = k F p I ≫ g) :
    ProfiniteChart.map F p coord ≫ ProfiniteChart.map F p left ≫ g = g := by
  apply test_ext F p
  intro z
  rw [← Category.assoc, test_comp, ← Category.assoc, test_comp]
  rcases covering z with hz | hz
  · rw [hz]
  have ht : test F p (left (coord z)) ≫ g = test F p (right (coord z)) ≫ g := by
    by_cases hm : coord z ∈ piece ∅
    · rw [(left_eq_right_iff _).mpr hm]
    obtain ⟨n, hn⟩ : ∃ n, pt n = coord z := by
      by_contra! ha
      exact hm fun n h ↦ (ha n h).elim
    rw [← hn, ← test_comp, ← test_comp, Category.assoc, Category.assoc]
    exact invariant_on F p I g h (ContinuousMap.const Unit (pt n))
      (fun _ ↦ (bar_le_iff hI _).mpr (hI.fin (Set.finite_singleton n))
        (show pt n ∈ bar {n} from Ultrafilter.mem_pure.mpr rfl))
  rwa [hz] at ht

theorem quotient_adic (hI : SupportIdeal I) (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    UniversalQuotient (fun _ ↦ True) σ (project F p I) := by
  have Z := po (j F p I) (k F p I)
  constructor
  · apply Z.hom_ext
    · change sheet F p I false ≫ _ = sheet F p I false ≫ _
      rw [← Category.assoc, hl, sheet_project, sheet_project]
    · change sheet F p I true ≫ _ = sheet F p I true ≫ _
      rw [← Category.assoc, hr, sheet_project, sheet_project]
  intro W _ f hf
  let g := sheet F p I false ≫ f
  have he : sheet F p I true ≫ f = g := by rw [← hl, Category.assoc, hf]
  have hg : j F p I ≫ g = k F p I ≫ g := by
    change j F p I ≫ sheet F p I false ≫ f = _
    rw [← Category.assoc, Z.w, Category.assoc]
    exact congrArg (fun t ↦ k F p I ≫ t) he
  have hh := factor F p I hI g hg
  refine ⟨ProfiniteChart.map F p left ≫ g, Z.hom_ext ?_ ?_, ?_⟩
  · change sheet F p I false ≫ _ = _
    rw [← Category.assoc, sheet_project]
    exact hh
  · change sheet F p I true ≫ _ = _
    rw [← Category.assoc, sheet_project]
    exact hh.trans he.symm
  · intro v hv
    change v = ProfiniteChart.map F p left ≫ sheet F p I false ≫ f
    rw [← Category.assoc]
    change v = probeMap F p I ≫ f
    rw [← hv, ← Category.assoc, probe_project, Category.id_comp]

/-- An actual quasi-compact, non-quasi-separated analytic adic space
covered by two affinoid perfectoids and the involution on it. -/
theorem adic_result (hI : SupportIdeal I) (hp : Set.univ ∉ I) :
    (actionSpace F p I).IsAnalytic ∧ CompactSpace (actionSpace F p I).obj ∧
    ¬ QuasiSeparatedSpace (actionSpace F p I).obj ∧
    ∃ σ : actionSpace F p I ⟶ actionSpace F p I,
      σ ≫ σ = 𝟙 _ ∧ σ ≠ 𝟙 _ ∧ sheet F p I false ≫ σ = sheet F p I true ∧
      sheet F p I true ≫ σ = sheet F p I false ∧
      UniversalQuotient (fun _ ↦ True) σ (project F p I) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p I
  exact ⟨action_analytic F p I, action_compact F p I, action_not_quasiSeparated F p I hI hp,
    σ, hσ, action_nontrivial F p I hp hI σ hl, hl, hr, quotient_adic F p I hI σ hl hr⟩

end ScottishSixteen.Twisted
end
